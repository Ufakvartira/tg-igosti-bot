#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Готовый чат-бот для MAX (Long Polling) для заполнения договора найма квартиры гостем.
Гость выбирает квартиру (или переходит по диплинку), вводит:
  1. ФИО полностью
  2. Дату заезда
  3. Дату выезда
  4. Сервис бронирования (Авито, Суточно.ру, Островок, Циан или другой)
  5. Стоимость проживания с сервиса бронирования
После подтверждения бот формирует заполненный PDF-договор с правилами проживания
и отправляет его гостю (и опционально администратору).

Установка зависимостей:
    pip install requests reportlab

Запуск:
    1) Укажите BOT_TOKEN (токен бота MAX из раздела Чат-боты -> Настройки).
    2) При необходимости укажите ADMIN_USER_ID (ваш user_id в MAX для копий договоров).
    3) Запустите: python max_contract_bot.py
"""

import hashlib
import json
import csv
import zipfile
import threading
import os
import random
import re
import time
import logging
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional

import requests
import urllib3
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle, getSampleStyleSheet
from reportlab.lib.units import mm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph, SimpleDocTemplate, Spacer, Table, TableStyle
from reportlab.lib import colors

# ==============================================================================
# НАСТРОЙКИ БОТА (заполните перед запуском)
# ==============================================================================
# На Bothost токен подставляется автоматически из поля "Bot Token" в панели управления.
# Для локального запуска на ПК задайте переменную окружения MAX_BOT_TOKEN или впишите токен вместо "".
BOT_TOKEN = os.getenv("BOT_TOKEN") or os.getenv("MAX_BOT_TOKEN") or ""
ADMIN_USER_ID = os.getenv("MAX_ADMIN_USER_ID", "102548514")  # Например: "123456789" (необязательно)

API_BASE = "https://platform-api2.max.ru"
# Для platform-api2.max.ru требуется корневой сертификат Минцифры (Russian Trusted Root CA).
# Если он ещё не добавлен в систему/certifi, оставьте False; после установки сертификата поставьте True.
VERIFY_SSL = False
OUTPUT_DIR = Path("./generated_contracts")
OUTPUT_DIR.mkdir(parents=True, exist_ok=True)

# Данные Наймодателя
LANDLORD = {
    "name": "Индивидуальный предприниматель Канунников Владимир Сергеевич",
    "short_name": "ИП Канунников В.С.",
    "inn": "771001284350",
    "phone": "89273379436",
    "checkin_time": "14:00",
    "checkout_time": "12:00",
}

# Список квартир (поддерживаются диплинки ?start=apt_1 ... ?start=apt_5)
APARTMENTS: Dict[str, Dict[str, str]] = {
    "1": {
        "title": "Жквартира",
        "address": "г. Уфа, ул. Пархоменко, д. 156Ж, кв. 92",
    },
    "2": {
        "title": "Жстудия",
        "address": "г. Уфа, ул. Пархоменко, д. 156Ж, кв. 92",
    },
    "3": {
        "title": "Квартира на Ибрагимова",
        "address": "г. Уфа, б-р Ибрагимова, д. 90/2, кв. 476",
    },
    "4": {
        "title": "Черника",
        "address": "г. Уфа, ул. Пархоменко, д. 156А, кв. 4",
        "checkin_time": "15:00",
        "checkout_time": "13:00",
    },
    "5": {
        "title": "Оливка",
        "address": "г. Уфа, ул. Пархоменко, д. 156А, кв. 4",
        "checkin_time": "15:00",
        "checkout_time": "13:00",
    },
}

BOOKING_SOURCES = ["Авито", "Суточно.ру", "Островок", "Циан", "Напрямую", "Другой сервис"]


GUEST_GREETING_GENITIVE = {
    "1": "Жквартиры",
    "2": "Жстудии",
    "3": "Квартиры на Ибрагимова",
    "4": "Черники",
    "5": "Оливки",
}


def build_guest_greeting_text(apt_id: str) -> str:
    apt = APARTMENTS[apt_id]
    gen = GUEST_GREETING_GENITIVE.get(apt_id, apt["title"])
    addr = apt["address"].replace("г. Уфа, ", "Уфа, ").replace("д. ", "")
    ci, co = get_apt_times(apt_id)
    return (
        f"Здравствуйте! Спасибо за бронь «{gen}» ({addr}). Заезд с {ci}, выезд до {co}.\n\n"
        "Для бесконтактного заселения найдите в поиске бот «Гид гостя» "
        "(договор, оплата, код от замка, видео, Wi-Fi, гид по району):\n"
        "• MAX: @id771001284350_bot\n"
        "• Telegram: @igosti_ufa_bot\n\n"
        f"Нажмите «Начать» / «Запустить» и выберите «{apt['title']}». "
        "По вопросам пишите в боте или сюда — мы на связи!"
    )


def get_apt_times(apt_id: str) -> tuple[str, str]:
    """Возвращает (checkin_time, checkout_time) для квартиры. Для 156А (4, 5) — 15:00 / 13:00."""
    apt = APARTMENTS.get(str(apt_id), {})
    return (
        apt.get("checkin_time", LANDLORD["checkin_time"]),
        apt.get("checkout_time", LANDLORD["checkout_time"]),
    )

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
)
logger = logging.getLogger("max_contract_bot")

# Простое хранилище состояний диалога в памяти: {user_id: {...}}
USER_SESSIONS: Dict[int, Dict[str, Any]] = {}
# Временное хранилище подписанных заявок, ожидающих кнопки "Одобрить договор": {guest_user_id: {...}}
PENDING_APPROVALS: Dict[int, Dict[str, Any]] = {}

# ==============================================================================
# ИНТЕГРАЦИЯ С TTLOCK OPEN PLATFORM (euapi.ttlock.com) И BOTHELP «ГИД ГОСТЯ»
# Все секреты задаются в Bothost -> Настройки -> Переменные окружения.
# ==============================================================================
TTLOCK_API_BASE = os.getenv("TTLOCK_API_BASE", "https://euapi.ttlock.com").rstrip("/")
TTLOCK_CLIENT_ID = os.getenv("TTLOCK_CLIENT_ID", "").strip()
TTLOCK_CLIENT_SECRET = os.getenv("TTLOCK_CLIENT_SECRET", "").strip()
TTLOCK_USERNAME = os.getenv("TTLOCK_USERNAME", "").strip()
TTLOCK_PASSWORD = os.getenv("TTLOCK_PASSWORD", "")
TTLOCK_BEFORE_CHECKIN_MIN = int(os.getenv("TTLOCK_BEFORE_CHECKIN_MIN", "0") or 0)
TTLOCK_AFTER_CHECKOUT_MIN = int(os.getenv("TTLOCK_AFTER_CHECKOUT_MIN", "0") or 0)
# Часовой пояс Уфы (UTC+5) для точного расчёта начала/окончания действия кода
UFA_TZ = timezone(timedelta(hours=5))

# Привязка замков к квартирам через переменные окружения (можно несколько lockId через запятую)
# Например: TTLOCK_LOCK_IDS_1="123456,789012"
def get_apartment_lock_ids(apt_id: str) -> List[int]:
    raw = os.getenv(f"TTLOCK_LOCK_IDS_{apt_id}", "").strip()
    ids: List[int] = []
    for part in raw.split(","):
        part = part.strip()
        if part.isdigit():
            ids.append(int(part))
    return ids


# Диплинки блоков-инструкций в BotHelp («Гид гостя»), задаются в env:
# BOTHELP_GUIDE_URL_1 ... BOTHELP_GUIDE_URL_5
BOTHELP_GUIDE_URLS: Dict[str, str] = {
    str(i): os.getenv(f"BOTHELP_GUIDE_URL_{i}", "").strip() for i in range(1, 6)
}

# Постоянный каталог данных на Bothost (/app/data) или локальная папка ./data
DATA_DIR = Path(os.getenv("DATA_DIR", "/app/data" if Path("/app/data").exists() else "./data"))
DATA_DIR.mkdir(parents=True, exist_ok=True)
VIDEOS_DB_PATH = DATA_DIR / "videos.json"
TRASH_VIDEOS_DB_PATH = DATA_DIR / "trash_videos.json"
AFISHA_DB_PATH = DATA_DIR / "afisha.json"
SIGHTS_DB_PATH = DATA_DIR / "sights.json"
BOOKINGS_DB_PATH = DATA_DIR / "bookings.json"
CONTRACTS_DIR = DATA_DIR / "contracts"
CONTRACTS_DIR.mkdir(parents=True, exist_ok=True)
GUESTS_XLSX_PATH = DATA_DIR / "guests.xlsx"
GUESTS_CSV_PATH = DATA_DIR / "guests.csv"
EXCEL_LOCK = threading.Lock()
# ID горничной в MAX (укажите в Bothost -> Переменные окружения -> CLEANER_USER_ID)
CLEANER_USER_ID = os.getenv("CLEANER_USER_ID", "").strip()
# Время автоматического напоминания в день выезда (по Уфе, UTC+5)
CHECKOUT_REMINDER_TIME = os.getenv("CHECKOUT_REMINDER_TIME", "10:30").strip()


def load_bookings() -> Dict[str, Dict[str, Any]]:
    if not BOOKINGS_DB_PATH.exists():
        return {}
    try:
        data = json.loads(BOOKINGS_DB_PATH.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception as exc:
        logger.warning("Не удалось прочитать bookings.json: %s", exc)
        return {}


def save_bookings(bookings: Dict[str, Dict[str, Any]]) -> None:
    BOOKINGS_DB_PATH.write_text(json.dumps(bookings, ensure_ascii=False, indent=2), encoding="utf-8")

# Коллаж с 5 квартирами (кладётся рядом с main.py в репозиторий GitHub)
COLLAGE_PATH = Path(__file__).resolve().parent / "apartments_collage_v3.png"

# Кэш одобренных гостей (чтобы работала кнопка «Запросить ссылку на домофон/шлагбаум»)
APPROVED_GUESTS: Dict[int, Dict[str, Any]] = {}
# Состояние загрузки видео администратором: {admin_user_id: apt_id}
ADMIN_VIDEO_UPLOAD: Dict[int, str] = {}
ADMIN_AFISHA_EDIT: Dict[int, bool] = {}
ADMIN_SIGHT_UPLOAD: Dict[int, bool] = {}
ADMIN_TRASH_UPLOAD: Dict[int, str] = {}
ADMIN_LINK_REPLY: Dict[int, Dict[str, Any]] = {}
ADMIN_PAY_REPLY: Dict[int, Dict[str, Any]] = {}
GUEST_AWAITING_PAYMENT: Dict[int, Dict[str, Any]] = {}
GUEST_FEEDBACK_PENDING: Dict[int, Dict[str, Any]] = {}
GUEST_SUPPORT_PENDING: Dict[int, Dict[str, Any]] = {}
ADMIN_GUEST_REPLY: Dict[int, Dict[str, Any]] = {}
YANDEX_REVIEWS_URL = "https://yandex.ru/maps/org/igosti/225686890487/reviews/"
# Кэш загруженного токена коллажа
_COLLAGE_TOKEN_CACHE: Optional[str] = None



def append_guest_to_excel(row: Dict[str, Any]) -> Path:
    """Добавляет строку с данными подписанного договора в /app/data/guests.xlsx (с резервом CSV, если openpyxl не установлен)."""
    headers = [
        "Дата подписания",
        "ФИО гостя",
        "Дата заезда",
        "Дата выезда",
        "Стоимость (руб.)",
        "Телефон",
        "Электронка",
        "Квартира",
        "Сервис",
    ]
    values = [
        row.get("signed_at", ""),
        row.get("full_name", ""),
        row.get("checkin_date", ""),
        row.get("checkout_date", ""),
        row.get("price", ""),
        row.get("phone", ""),
        row.get("email", ""),
        row.get("apt_title", ""),
        row.get("booking_source", ""),
    ]
    with EXCEL_LOCK:
        try:
            from openpyxl import Workbook, load_workbook
            from openpyxl.styles import Font, PatternFill, Alignment

            if GUESTS_XLSX_PATH.exists():
                wb = load_workbook(GUESTS_XLSX_PATH)
                ws = wb.active
            else:
                wb = Workbook()
                ws = wb.active
                ws.title = "Гости"
                ws.append(headers)
                header_fill = PatternFill(start_color="E8F0FE", end_color="E8F0FE", fill_type="solid")
                header_font = Font(bold=True, color="1F2937")
                for col_idx, _ in enumerate(headers, start=1):
                    cell = ws.cell(row=1, column=col_idx)
                    cell.fill = header_fill
                    cell.font = header_font
                    cell.alignment = Alignment(horizontal="center", vertical="center")
                ws.freeze_panes = "A2"
                ws.auto_filter.ref = "A1:I1"
                widths = [20, 32, 14, 14, 18, 18, 28, 18, 16]
                for col_idx, w in enumerate(widths, start=1):
                    ws.column_dimensions[chr(64 + col_idx)].width = w

            ws.append(values)
            ws.auto_filter.ref = f"A1:I{ws.max_row}"
            price_digits = re.sub(r"\D+", "", str(row.get("price", "")))
            if price_digits:
                ws.cell(row=ws.max_row, column=5).value = int(price_digits)
            wb.save(GUESTS_XLSX_PATH)
            return GUESTS_XLSX_PATH
        except ImportError:
            logger.warning("openpyxl не установлен — сохраняю запись гостя в CSV: %s", GUESTS_CSV_PATH)
            file_exists = GUESTS_CSV_PATH.exists()
            with GUESTS_CSV_PATH.open("a", encoding="utf-8-sig", newline="") as f:
                writer = csv.writer(f, delimiter=";")
                if not file_exists:
                    writer.writerow(headers)
                writer.writerow(values)
            return GUESTS_CSV_PATH


def normalize_email(raw_text: str) -> Optional[str]:
    cleaned = raw_text.strip()
    if re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", cleaned):
        return cleaned.lower()
    return None



def _find_coupon_font(bold: bool = False) -> Optional[str]:
    candidates = (
        [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
            "/usr/share/fonts/truetype/freefont/FreeSansBold.ttf",
            "/usr/share/fonts/truetype/noto/NotoSans-Bold.ttf",
        ]
        if bold
        else [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
            "/usr/share/fonts/truetype/freefont/FreeSans.ttf",
            "/usr/share/fonts/truetype/noto/NotoSans-Regular.ttf",
        ]
    )
    for c in candidates:
        if Path(c).exists():
            return c
    return None


def generate_discount_coupon_png(guest_name: str, out_path: Path) -> Optional[Path]:
    """Генерирует именной купон PNG (1200x640) на скидку 10% для гостя, поставившего оценку 5/5."""
    try:
        from PIL import Image, ImageDraw, ImageFont
    except ImportError:
        logger.warning("Pillow не установлен — купон-картинка пропущена (установите Pillow из requirements.txt).")
        return None

    bold_path = _find_coupon_font(bold=True)
    reg_path = _find_coupon_font(bold=False)
    if not bold_path or not reg_path:
        logger.warning("Не найден кириллический TTF-шрифт для генерации купона.")
        return None

    W, H = 1200, 640
    img = Image.new("RGB", (W, H), "#0F172A")
    draw = ImageDraw.Draw(img)

    for y in range(H):
        t = y / (H - 1)
        r = int(15 + (17 - 15) * t)
        g = int(23 + (74 - 23) * t)
        b = int(42 + (70 - 42) * t)
        draw.line([(0, y), (W, y)], fill=(r, g, b))

    overlay = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    od = ImageDraw.Draw(overlay)
    od.ellipse([W - 360, -140, W + 140, 360], fill=(245, 197, 99, 28))
    od.ellipse([-180, H - 300, 280, H + 160], fill=(245, 197, 99, 22))
    od.rounded_rectangle([36, 36, W - 36, H - 36], radius=28, outline=(245, 197, 99, 190), width=3)
    od.rounded_rectangle([50, 50, W - 50, H - 50], radius=22, outline=(245, 197, 99, 70), width=1)
    img = Image.alpha_composite(img.convert("RGBA"), overlay).convert("RGB")
    draw = ImageDraw.Draw(img)

    for cx in (36, W - 36):
        draw.ellipse([cx - 22, H // 2 - 22, cx + 22, H // 2 + 22], fill="#0B1220")

    f_badge = ImageFont.truetype(bold_path, 22)
    f_big = ImageFont.truetype(bold_path, 92)
    f_sub = ImageFont.truetype(bold_path, 26)
    f_desc = ImageFont.truetype(reg_path, 24)
    f_code = ImageFont.truetype(bold_path, 30)
    f_foot = ImageFont.truetype(reg_path, 22)

    greeting_line = f"{guest_name}, вы лучший гость!"
    name_size = 34
    f_name = ImageFont.truetype(bold_path, name_size)
    while name_size > 22:
        bb_n = draw.textbbox((0, 0), greeting_line, font=f_name)
        if (bb_n[2] - bb_n[0]) <= 1020:
            break
        name_size -= 2
        f_name = ImageFont.truetype(bold_path, name_size)

    def draw_centered(y_pos: float, txt: str, font_obj: Any, fill_color: str) -> None:
        bb = draw.textbbox((0, 0), txt, font=font_obj)
        tw = bb[2] - bb[0]
        draw.text(((W - tw) / 2, y_pos), txt, font=font_obj, fill=fill_color)

    badge = "iГОСТИ  •  УФА"
    bb_b = draw.textbbox((0, 0), badge, font=f_badge)
    bw = (bb_b[2] - bb_b[0]) + 48
    bh = 44
    bx0 = (W - bw) / 2
    by0 = 76
    draw.rounded_rectangle([bx0, by0, bx0 + bw, by0 + bh], radius=22, fill="#F5C563")
    draw.text((bx0 + 24, by0 + 10), badge, font=f_badge, fill="#0F172A")

    draw_centered(148, "СКИДКА 10%", f_big, "#F5C563")
    draw_centered(258, "НА СЛЕДУЮЩЕЕ ПРЯМОЕ БРОНИРОВАНИЕ", f_sub, "#E2E8F0")

    for x in range(110, W - 110, 22):
        draw.line([(x, 318), (min(x + 12, W - 110), 318)], fill="#64748B", width=2)

    draw_centered(346, greeting_line, f_name, "#FFFFFF")
    draw_centered(396, "Спасибо за вашу высокую оценку 5 / 5 ★", f_desc, "#CBD5E1")

    code_txt = "ПРОСТО ПОКАЖИТЕ ЭТОТ КУПОН"
    cb = draw.textbbox((0, 0), code_txt, font=f_code)
    cw = (cb[2] - cb[0]) + 72
    ch = 64
    cx0 = (W - cw) / 2
    cy0 = 452
    draw.rounded_rectangle([cx0, cy0, cx0 + cw, cy0 + ch], radius=14, fill="#1E293B", outline="#F5C563", width=2)
    draw.text((cx0 + 36, cy0 + 16), code_txt, font=f_code, fill="#FDE68A")

    draw_centered(536, "ПРЯМАЯ БРОНЬ БЕЗ КОМИССИЙ:", ImageFont.truetype(bold_path, 16), "#CBD5E1")
    draw_centered(560, "igosti.ru   •   8 927 337-94-36 (Владимир)", ImageFont.truetype(bold_path, 24), "#F5C563")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    img.save(out_path, format="PNG")
    return out_path


TRASH_GROUP_BY_APT: Dict[str, str] = {
    "1": "zh",
    "2": "zh",
    "3": "grand",
    "4": "a",
    "5": "a",
}

TRASH_GROUP_LABELS: Dict[str, str] = {
    "zh": "156Ж (Жквартира и Жстудия)",
    "grand": "Grand&Grand (Ибрагимова, 90/2)",
    "a": "156А (Черника и Оливка)",
}


def load_trash_videos() -> Dict[str, str]:
    if not TRASH_VIDEOS_DB_PATH.exists():
        return {}
    try:
        data = json.loads(TRASH_VIDEOS_DB_PATH.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def save_trash_videos(data: Dict[str, str]) -> None:
    TRASH_VIDEOS_DB_PATH.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")


def build_faq_text(topic: str, apt_id: str) -> str:
    apt_title = APARTMENTS.get(apt_id, {}).get("title", "квартиры")
    if topic == "wifi":
        if apt_id == "3":
            return (
                f"📶 Wi-Fi — «{apt_title}»\n\n"
                "• Сеть: Vozduh\n"
                "• Пароль: 6n5b4v3c2x1z\n\n"
                "Также в квартире есть QR-код для быстрого подключения."
            )
        return (
            f"📶 Wi-Fi — «{apt_title}»\n\n"
            "• Сеть: vozduh\n"
            "• Пароль: 6y5t4r3e2w1q"
        )

    if topic == "parking":
        if apt_id == "3":
            return (
                f"🅿️ Парковка и въезд — «{apt_title}» (Ибрагимова, 90/2)\n\n"
                "• Подъедьте к шлагбауму, нажмите кнопку «Секция А» и скажите: «На заселение в 476 кв.».\n"
                "• В подъезде нажмите кнопку «Консьерж» и скажите: «На заселение в 476 кв.».\n"
                "• В квартире вас ждёт магнит от шлагбаума и домофона — не забудьте оставить его при выезде!"
            )
        if apt_id in {"1", "2"}:
            return (
                f"🅿️ Парковка и въезд — «{apt_title}» (Пархоменко, 156Ж)\n\n"
                "• Въезд в ЖК — по 24-часовой ссылке от администратора: подъедьте к шлагбауму, перейдите по ссылке и нажмите на замочек.\n"
                "• Если нужна свежая ссылка — нажмите «🔑 Запросить ссылку на шлагбаум».\n"
                "• Ближе к дому установлены болларды (выдвижные столбы) — через них проезда нет. Паркуйтесь на любом свободном месте без ограничений и дойдите пешком до самого конца дома (последний подъезд)."
            )
        return (
            f"🅿️ Парковка и въезд — «{apt_title}» (Пархоменко, 156А)\n\n"
            "• Въезд в ЖК — по 24-часовой ссылке от администратора: подъедьте к шлагбауму, перейдите по ссылке и нажмите на замочек.\n"
            "• Если нужна свежая ссылка — нажмите «🔑 Запросить ссылку на шлагбаум».\n"
            "• Парковка общественная — можно занимать любое свободное место, где нет ограничений."
        )

    if topic == "appliances":
        iron_line = (
            "• Утюг и гладильная доска: в шкафу внутри квартиры."
            if apt_id == "3"
            else "• Утюг и гладильная доска: в общем шкафу в коридоре."
        )
        coffee_block = ""
        if apt_id in {"1", "2", "3"}:
            coffee_block = (
                "\n\n☕ Кофеварка Kitfort KT-728 (капельная):\n"
                "1. Залейте воду комнатной температуры в резервуар (не выше отметки MAX; не заливайте горячую воду или молоко).\n"
                "2. Поставьте воронку с фильтром (ручка в углубление) и насыпьте молотый кофе (~1 ч. л. с горкой на чашку 130 мл).\n"
                "3. Закройте крышку, поставьте кофейник на платформу и нажмите «Пуск/Стоп».\n"
                "4. Через ~1 мин после того как кофе перестанет капать — можно разливать. Подогрев работает ~40 минут, затем кофеварка выключится сама."
            )
        return (
            f"📺 Техника и быт — «{apt_title}»\n\n"
            "🧺 Стиральная машина (внизу): рядом стоит контейнер с гелем и мерным стаканчиком — залейте гель (или засыпьте свой порошок) и положите стаканчик прямо в барабан с бельём.\n\n"
            "🌬 Сушильная машина (сверху): перед запуском проверьте, что резервуар для воды пуст (он находится там же, где лоток для порошка у стиральной машины — потяните на себя, вылейте воду и вставьте обратно). "
            "Оптимальный режим: «Сушка в шкаф», уровень сушки — 3-я шкала (время окончания отобразится на дисплее).\n\n"
            "🔥 Варочная панель: если не включается — возможно, включена защита от детей. Зажмите и удерживайте кнопку «замочек»/«ключик» до звукового сигнала.\n\n"
            "• Фен: в тумбочке под раковиной в ванной.\n"
            f"{iron_line}\n"
            "• Горячая вода / бойлер: если отключили горячую воду и нужен бойлер — напишите администратору."
            f"{coffee_block}"
        )

    if topic == "trash":
        if apt_id == "3":
            return (
                f"🗑 Мусорные контейнеры — «{apt_title}»\n\n"
                "При выходе из подъезда поверните налево — контейнеры расположены рядом с домом.\n"
                "Большая просьба не оставлять мусор и пищу в квартире после выезда 🙏"
            )
        if apt_id in {"1", "2"}:
            return (
                f"🗑 Мусорные контейнеры — «{apt_title}»\n\n"
                "Выйдите из подъезда и пройдите направо вдоль дома мимо парковки — за углом крытая контейнерная площадка.\n"
                "Большая просьба не оставлять мусор после выезда 🙏"
            )
        return (
            f"🗑 Мусорные контейнеры — «{apt_title}»\n\n"
            "При выходе из подъезда поверните налево к контейнерной площадке "
            "(можно также выйти с другой стороны и пройти направо через калитку — подходит магнит от квартиры).\n"
            "Большая просьба не оставлять мусор после выезда 🙏"
        )
    return ""



DEFAULT_UFA_AFISHA = (
    "🎭 Куда сходить в Уфе — актуальная подборка iГости\n\n"
    "🎄 Праздничные программы:\n"
    "• Деревня Деда Мороза (парк Millennium, Дёма) — сеансы 13:00, 16:00 и 19:00, от 400–650 ₽ (0+).\n"
    "• Ледовое шоу «Тайна семьи Деда Мороза» (Дворец спорта) — 3 января, от 750 ₽.\n"
    "• Сказки в театрах (2–4 января): «Буратино-Remake» (Театр им. Гафури), «Летучий корабль» (Театр оперы и балета), «Дед Мороз и школа богатырей» (ГКЗ «Башкортостан»), от 300–500 ₽.\n\n"
    "🎮 VR-клубы и арены:\n"
    "• ZAGA-GAME (ТДК «Гостиный двор») — до 10 игроков, дети от 6 лет, от 400 ₽/чел.\n"
    "• WARPOINT (ул. Свердлова, 90) — командные игры 5×5 до 10 чел., от 8 лет, от 900 ₽/чел.\n"
    "• VR HAB (ул. Новожёнова, 9/2) — арена до 16 чел. с зоной отдыха, от 700 ₽/чел.\n\n"
    "🎳 Игровые центры и боулинг:\n"
    "• TeikaBoom (ТРЦ «Планета», ул. Энтузиастов, 20) — боулинг, батуты, лабиринты.\n"
    "• «Мегаполис» (ул. Менделеева, 137) — боулинг, автоматы, кино.\n"
    "• «Весёлый Роджер» (парк Якутова) — боулинг, автоматы и прогулка по парку.\n\n"
    "🧖 Бани и тёплые бассейны:\n"
    "• «Уфимские бани» (б-р Ибрагимова, 88, ТЦ «Три кита», 2 эт. — совсем рядом с квартирами!) — "
    "большая парная, купель, джакузи, ресторан. Пн, ср–пт 12:00–24:00; вт (женский день), сб–вс 10:00–24:00.\n"
    "• «Малина» (ул. Герцена, 53А) — парные, бассейн, бильярд (800–2 600 ₽/час).\n"
    "• «Свояк» (ул. Энтузиастов, 3) — 5 залов, крытый бассейн, бильярд (1 000–1 800 ₽/час).\n"
    "• За городом: «Берлога» (Кармаскалинский р-н), «Два Озера» (Нагаево), «Близкий круг» (Чесноковка).\n\n"
    "🎟 Все концерты, кино, театры и билеты на ваши даты:\n"
    "https://afisha.yandex.ru/ufa\n\n"
    "Если нужна рекомендация под ваш вкус или время — нажмите «💬 Задать вопрос администратору»!"
)

UPSELL_SERVICES: Dict[str, str] = {
    "early_late": "⏰ Ранний заезд / поздний выезд",
    "extend": "📅 Продлить проживание",
    "cleaning": "🧹 Доп. уборка / смена белья",
    "highchair": "🪑 Детский стульчик для кормления",
    "slippers": "🥿 Тапочки — 100 ₽",
    "dental": "🪥 Зубной набор — 50 ₽",
}



def load_afisha_text() -> str:
    if AFISHA_DB_PATH.exists():
        try:
            data = json.loads(AFISHA_DB_PATH.read_text(encoding="utf-8"))
            txt = (data.get("text") or "").strip() if isinstance(data, dict) else ""
            if txt:
                return txt
        except Exception:
            pass
    return DEFAULT_UFA_AFISHA


def save_afisha_text(text: str) -> None:
    AFISHA_DB_PATH.write_text(json.dumps({"text": text}, ensure_ascii=False, indent=2), encoding="utf-8")


def build_upsell_rows(apt_id: str) -> List[List[Dict[str, str]]]:
    return [
        [{"type": "callback", "text": label, "payload": f"upsell:{key}:{apt_id}"}]
        for key, label in UPSELL_SERVICES.items()
    ]




DEFAULT_UFA_SIGHTS = (
    "📸 Главные достопримечательности Уфы\n\n"
    "1. Парк им. И. Якутова (рядом с квартирами!) — озеро, прогулочные аллеи и семейный отдых.\n"
    "2. Памятник Салавату Юлаеву — главный символ Уфы и лучшая смотровая площадка над рекой Белой.\n"
    "3. Арт-КВАДРАТ — атмосферное городское пространство в историческом центре с кафе, стрит-артом и событиями.\n"
    "4. Набережная реки Белой — просторный променад для прогулок и красивых фото.\n"
    "5. Монумент Дружбы — знаковый исторический памятник на берегу реки Белой.\n"
    "6. Мечеть «Ляля-Тюльпан» — узнаваемая архитектура в форме раскрывшегося бутона тюльпана.\n"
    "7. «Уфа-Арена» — главная спортивная и концертная площадка, домашняя арена ХК «Салават Юлаев».\n"
    "8. «Огни Уфы» — популярный развлекательный комплекс и концертная площадка (концерты, стендап, шоу)."
)


def load_sights() -> List[Dict[str, str]]:
    if not SIGHTS_DB_PATH.exists():
        return []
    try:
        data = json.loads(SIGHTS_DB_PATH.read_text(encoding="utf-8"))
        return data if isinstance(data, list) else []
    except Exception:
        return []


def save_sights(items: List[Dict[str, str]]) -> None:
    SIGHTS_DB_PATH.write_text(json.dumps(items, ensure_ascii=False, indent=2), encoding="utf-8")


def build_nearby_text(apt_id: str) -> str:
    apt_title = APARTMENTS.get(apt_id, {}).get("title", "квартиры")
    if apt_id == "3":
        cafe_block = (
            "☕ Кофе и завтраки:\n"
            "• «Не просто кофе» — б-р Ибрагимова, 90/2, 1 этаж (прямо в вашем доме!).\n"
            "• Пекарня «Смена вкуса» — ул. Пархоменко, 156, 1 этаж (сырники, скрэмбл, каши, выпечка, кофе, ланчи).\n"
            "• «Бистро Ланч» — ул. Пархоменко, 156, 3 этаж (ТЦ «ЯЙ», быстрый обед).\n"
            "• «Брауни» — пекарня-кондитерская возле парка им. И. Якутова (ул. Ленина, 75 — свежая выпечка, десерты, завтраки).\n"
            "• Кафе «Борисов» — ул. Пархоменко, 156Б."
        )
    else:
        cafe_block = (
            "☕ Кофе, завтраки и обед:\n"
            "• Пекарня «Смена вкуса» — ул. Пархоменко, 156, 1 этаж (сырники, скрэмбл, каши, выпечка, кофе, ланчи).\n"
            "• «Бистро Ланч» — ул. Пархоменко, 156, 3 этаж (ТЦ «ЯЙ», быстрый обед).\n"
            "• «Не просто кофе» — б-р Ибрагимова, 90/2, 1 этаж (рядом в соседнем ЖК).\n"
            "• «Брауни» — пекарня-кондитерская возле парка им. И. Якутова (ул. Ленина, 75 — свежая выпечка, десерты, завтраки).\n"
            "• Кафе «Борисов» — ул. Пархоменко, 156Б."
        )
    return (
        f"🍽 Где поесть и что рядом — «{apt_title}»\n\n"
        f"{cafe_block}\n\n"
        "✨ Необычные и видовые рестораны Уфы:\n"
        "• «Вид сверху» — ул. 50 лет СССР, 34, 25 этаж (БЦ «Статус»). Панорамный ресторан и спортбар с видом на город с высоты ~100 м.\n"
        "• «Pan Asia HoGo» (Хого) — ул. Октябрьской Революции, 3 (ежедневно 12:00–00:00). Первый в Уфе ресторан с конвейерным столом — готовите блюда прямо в своём котелке.\n"
        "• «Sky Lounge» — ул. Цюрупы, 7, 8 этаж (крыша отеля Sheratonplaza). Панорамный вид на центр и Забелье, коктейли.\n"
        "• «Высота 22» — ул. Менделеева, 160/9. Панорамный ресторанный комплекс на высоте.\n\n"
        "🥘 Башкирская национальная кухня:\n"
        "• «Дуслык» — ул. Крупской, 9 (совсем рядом!). Бешбармак, тукмас, кыстыбый, блюда из конины и утки, башкирский чай. Вс–чт 12:00–00:00, пт–сб 12:00–01:00.\n"
        "• «Азык-Тулек» — ул. Карла Маркса, 3Б (ежедневно 12:00–00:00). Современная башкирская кухня из локальных продуктов, десерты с мёдом и национальные костюмы для фото.\n"
        "• «Honey» (Хани) — ул. Октябрьской Революции, 78 (пн–сб 13:00–00:00). Современная подача традиционных блюд: бешбармак, зур бэлеш, кыстыбый, медовые десерты.\n"
        "• «Kumpan Terra» — ул. 50-летия Октября, 20. Локальная башкирская кухня и этнический интерьер (абажуры в виде юрт, стойка в виде реки Агидель).\n"
        "• «Aibat Hallyar» — ул. Свердлова, 100 (круглосуточно). Популярный башкирский стритфуд: кыстыбый с разными начинками по домашним рецептам.\n\n"
        "🛒 Продукты и покупки (всё рядом — ТЦ «ЯЙ», ул. Пархоменко, 156):\n"
        "• Гипермаркет «Лента» — 1 этаж, ежедневно 08:00–23:00.\n"
        "• Банкоматы на 1 этаже: Т-Банк, Сбербанк, Уралсиб, Газпромбанк.\n"
        "• DNS (техника, 2 этаж), Rich Family (детские товары) и фудкорт (3 этаж).\n\n"
        "💊 Аптеки:\n"
        "• «Фармленд» — ул. Пархоменко, 156, 1 этаж (08:00–23:00).\n"
        "• «Фармленд» (круглосуточная 24/7) — ул. Айская, 72.\n\n"
        "💡 Нужны ближайшие супермаркеты или доставка? Нажмите «🛒 Продукты» ниже!"
    )


def build_groceries_text(apt_id: str) -> str:
    apt_title = APARTMENTS.get(apt_id, {}).get("title", "квартиры")
    if apt_id == "3":
        header_note = "Ближе всего к Grand&Grand (б-р Ибрагимова, 90/2) — «Монетка», «Лента» и доставка «Самокат»:"
    else:
        header_note = "Ближе всего к квартирам на ул. Пархоменко — гипермаркет «Лента» (ТЦ «ЯЙ») и доставка «Самокат»:"
    return (
        f"🛒 Продукты рядом — «{apt_title}»\n"
        f"{header_note}\n\n"
        "• Гипермаркет «Лента» — ул. Пархоменко, 156, 1 этаж (ТЦ «ЯЙ»), ежедневно 08:00–23:00. "
        "Большой выбор продуктов, готовая еда, рядом банкоматы и аптека.\n"
        "• «Монетка» — б-р Ибрагимова, 88, 1 этаж (ТЦ «Три кита»), ежедневно 08:00–23:00. "
        "Ближайшая к Grand&Grand! (Ещё одна: б-р Ибрагимова, 19А.)\n"
        "• «Чижик» — б-р Ибрагимова, 57, 1 этаж, ежедневно 09:00–21:00. "
        "Выгодные цены на базовые продукты.\n"
        "• «Пятёрочка» — б-р Ибрагимова, 21, ежедневно 08:00–23:00. "
        "(Обратите внимание: старая точка на ул. Пархоменко, 156/1 закрыта.)\n"
        "• «Самокат» — быстрая доставка продуктов и готовой еды от 15 минут прямо до двери "
        "через приложение «Самокат» (даркстор рядом, на б-р Ибрагимова, 88)."
    )


def build_guest_faq_rows(apt_id: str) -> List[List[Dict[str, str]]]:
    return [
        [
            {"type": "callback", "text": "📶 Wi-Fi", "payload": f"faq:wifi:{apt_id}"},
            {"type": "callback", "text": "🅿️ Парковка", "payload": f"faq:parking:{apt_id}"},
        ],
        [
            {"type": "callback", "text": "📺 Техника и быт", "payload": f"faq:appliances:{apt_id}"},
            {"type": "callback", "text": "🗑 Мусорные контейнеры", "payload": f"faq:trash:{apt_id}"},
        ],
        [
            {"type": "callback", "text": "➕ Доп. услуги", "payload": f"upsell_menu:{apt_id}"},
            {"type": "callback", "text": "🎭 Афиша Уфы", "payload": f"afisha:view:{apt_id}"},
        ],
        [
            {"type": "callback", "text": "🍽 Где поесть / рядом", "payload": f"nearby:view:{apt_id}"},
            {"type": "callback", "text": "📸 Достопримечательности", "payload": f"sights:view:{apt_id}"},
        ],
        [
            {"type": "callback", "text": "🛒 Продукты", "payload": f"groceries:view:{apt_id}"},
            {"type": "link", "text": "💙 VK (−5% бронь)", "url": "https://vk.ru/igosti"},
        ],
        [
            {"type": "link", "text": "⛸ Покататься на коньках", "url": "https://2gis.ru/ufa/search/%D0%9A%D0%B0%D1%82%D0%BA%D0%B8%20%D1%81%20%D0%BF%D1%80%D0%BE%D0%BA%D0%B0%D1%82%D0%BE%D0%BC%20%D0%BA%D0%BE%D0%BD%D1%8C%D0%BA%D0%BE%D0%B2"},
            {"type": "link", "text": "🎄 Новогодняя ёлка в Уфе", "url": "https://2gis.ru/ufa/search/%D0%BD%D0%BE%D0%B2%D0%BE%D0%B3%D0%BE%D0%B4%D0%BD%D1%8F%D1%8F%20%D1%91%D0%BB%D0%BA%D0%B0?m=55.958761%2C54.735922%2F10.85"},
        ],
    ]


def load_apartment_videos() -> Dict[str, List[Dict[str, str]]]:
    if not VIDEOS_DB_PATH.exists():
        return {}
    try:
        data = json.loads(VIDEOS_DB_PATH.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception as exc:
        logger.warning("Не удалось прочитать videos.json: %s", exc)
        return {}


def save_apartment_videos(videos: Dict[str, List[Dict[str, str]]]) -> None:
    VIDEOS_DB_PATH.write_text(json.dumps(videos, ensure_ascii=False, indent=2), encoding="utf-8")


# Готовые инструкции заселения для всех 5 квартир
CHECKIN_INSTRUCTIONS: Dict[str, str] = {
    "1": (
        "Это Владимир. Спасибо, что выбрали мои апартаменты для проживания! 🙏🤝🎉\n\n"
        "📍 Адрес: ул. Пархоменко, 156Ж, подъезд 2, этаж 2, кв. 92.\n"
        "🚪 Подъезд / домофон: код 920788 (порядок: трубка → код → трубка).\n"
        "🔑 Вход в апартаменты: при входе в квартиру ВАША ДВЕРЬ — ПРЯМО (табличка «ЖКВАРТИРА»).\n\n"
        "В квартире два отдельных объекта: ваша квартира (дверь прямо) и студия (дверь налево, там могут проживать другие гости). "
        "Большая просьба закрывать свою дверь и не оставлять вещи в коридоре.\n\n"
        "📶 Wi-Fi: логин vozduh | пароль 6y5t4r3e2w1q\n\n"
        "👍 У нас полностью дистанционный заезд — никого ждать с ключами не нужно!\n"
        "🛎️ Если захотите продлить проживание, напишите заранее, чтобы мы закрыли за вами даты.\n"
        "🛏️ Пожалуйста, напишите примерное время вашего выезда."
    ),
    "2": (
        "Это Владимир. Спасибо, что выбрали мои апартаменты для проживания! 🙏🤝🎉\n\n"
        "📍 Адрес: ул. Пархоменко, 156Ж, подъезд 2, этаж 2, кв. 92.\n"
        "🚪 Подъезд / домофон: код 920788 (порядок: трубка → код → трубка).\n"
        "🔑 Вход в апартаменты: при входе в квартиру ВАША ДВЕРЬ — НАЛЕВО (табличка «ЖСТУДИЯ»).\n\n"
        "В квартире два отдельных объекта: ваша студия (дверь налево) и квартира (дверь прямо, там могут проживать другие гости). "
        "Большая просьба закрывать свою дверь и не оставлять вещи в коридоре.\n\n"
        "📶 Wi-Fi: логин vozduh | пароль 6y5t4r3e2w1q\n\n"
        "👍 У нас полностью дистанционный заезд — никого ждать с ключами не нужно!\n"
        "🛎️ Если захотите продлить проживание, напишите заранее, чтобы мы закрыли за вами даты.\n"
        "🛏️ Пожалуйста, напишите примерное время вашего выезда."
    ),
    "3": (
        "Это Владимир. Спасибо, что выбрали мои апартаменты для проживания! 🙏🤝🎉\n\n"
        "📍 Адрес: б-р Ибрагимова, 90/2, секция А, подъезд 4, этаж 8, кв. 476.\n\n"
        "🚗 Заезд на машине (шлагбаум): подъедьте к шлагбауму, нажмите «Секция А» и скажите: «На заселение в кв. 476».\n"
        "🚪 Вход в подъезд: нажмите кнопку «Консьерж» и скажите: «На заселение в кв. 476».\n"
        "🔑 Магниты: в квартире вас ждут магниты от шлагбаума, домофона и двери (см. видео «Магниты Гранд»). "
        "Большая просьба не забыть оставить их в квартире при выезде!\n\n"
        "📶 Wi-Fi: QR-код есть в квартире. Вручную: логин Vozduh | пароль 6n5b4v3c2x1z\n\n"
        "👍 У нас полностью дистанционный заезд — никого ждать с ключами не нужно!\n"
        "🛎️ Если захотите продлить проживание, напишите заранее, чтобы мы закрыли за вами даты.\n"
        "🛏️ Пожалуйста, напишите примерное время вашего выезда."
    ),
    "4": (
        "Это Владимир. Спасибо, что выбрали мои апартаменты для проживания! 🙏🤝🎉\n\n"
        "📍 Адрес: ул. Пархоменко, 156А, подъезд 1, этаж 2, кв. 4.\n"
        "🚪 Подъезд / домофон: код 130788 (порядок: трубка → код → трубка).\n"
        "🔑 Вход в студию: ПРАВАЯ дверь внутри квартиры.\n\n"
        "📶 Wi-Fi: логин vozduh | пароль 6y5t4r3e2w1q\n\n"
        "🚗 Шлагбаум: ссылка на открытие действует до 24 часов (подъезжаете к шлагбауму, переходите по ссылке и нажимаете на замочек). "
        "Если понадобится свежая ссылка — нажмите кнопку «Запросить ссылку на домофон/шлагбаум» ниже, и я сразу пришлю новую!\n\n"
        "👍 У нас полностью дистанционный заезд — никого ждать с ключами не нужно!\n"
        "🛎️ Если захотите продлить проживание, напишите заранее, чтобы мы закрыли за вами даты.\n"
        "🛏️ Пожалуйста, напишите примерное время вашего выезда."
    ),
    "5": (
        "Это Владимир. Спасибо, что выбрали мои апартаменты для проживания! 🙏🤝🎉\n\n"
        "📍 Адрес: ул. Пархоменко, 156А, подъезд 1, этаж 2, кв. 4.\n"
        "🚪 Подъезд / домофон: код 130788 (порядок: трубка → код → трубка).\n"
        "🔑 Вход в студию: ЛЕВАЯ дверь внутри квартиры.\n\n"
        "📶 Wi-Fi: логин vozduh | пароль 6y5t4r3e2w1q\n\n"
        "🚗 Шлагбаум: ссылка на открытие действует до 24 часов (подъезжаете к шлагбауму, переходите по ссылке и нажимаете на замочек). "
        "Если понадобится свежая ссылка — нажмите кнопку «Запросить ссылку на домофон/шлагбаум» ниже, и я сразу пришлю новую!\n\n"
        "👍 У нас полностью дистанционный заезд — никого ждать с ключами не нужно!\n"
        "🛎️ Если захотите продлить проживание, напишите заранее, чтобы мы закрыли за вами даты.\n"
        "🛏️ Пожалуйста, напишите примерное время вашего выезда."
    ),
}


class TTLockClient:
    """Клиент для TTLock Open Platform Cloud API (только чтение замков и создание кодов)."""

    def __init__(self) -> None:
        self.access_token: Optional[str] = None
        self.expires_at: float = 0.0

    @property
    def is_configured(self) -> bool:
        return bool(TTLOCK_CLIENT_ID and TTLOCK_CLIENT_SECRET and TTLOCK_USERNAME and TTLOCK_PASSWORD)

    def _get_token(self) -> str:
        if self.access_token and time.time() < self.expires_at - 60:
            return self.access_token
        pwd_md5 = hashlib.md5(TTLOCK_PASSWORD.encode("utf-8")).hexdigest().lower()
        resp = requests.post(
            f"{TTLOCK_API_BASE}/oauth2/token",
            data={
                "clientId": TTLOCK_CLIENT_ID,
                "clientSecret": TTLOCK_CLIENT_SECRET,
                "username": TTLOCK_USERNAME,
                "password": pwd_md5,
            },
            timeout=20,
        )
        data = resp.json()
        if "access_token" not in data:
            raise RuntimeError(f"Ошибка авторизации TTLock: {data}")
        self.access_token = data["access_token"]
        self.expires_at = time.time() + int(data.get("expires_in", 7200))
        return self.access_token

    def list_locks(self) -> List[Dict[str, Any]]:
        token = self._get_token()
        resp = requests.get(
            f"{TTLOCK_API_BASE}/v3/lock/list",
            params={
                "clientId": TTLOCK_CLIENT_ID,
                "accessToken": token,
                "pageNo": 1,
                "pageSize": 100,
                "date": int(time.time() * 1000),
            },
            timeout=20,
        )
        data = resp.json()
        if data.get("errcode"):
            raise RuntimeError(f"Ошибка получения списка замков TTLock: {data}")
        return data.get("list") or []

    def add_period_passcode(
        self,
        lock_id: int,
        passcode: str,
        start_ms: int,
        end_ms: int,
        name: str,
    ) -> Dict[str, Any]:
        token = self._get_token()
        resp = requests.post(
            f"{TTLOCK_API_BASE}/v3/keyboardPwd/add",
            data={
                "clientId": TTLOCK_CLIENT_ID,
                "accessToken": token,
                "lockId": lock_id,
                "keyboardPwd": passcode,
                "keyboardPwdName": name[:50],
                "keyboardPwdType": 3,  # 3 = period (временный код на даты проживания)
                "startDate": start_ms,
                "endDate": end_ms,
                "addType": 2,  # 2 = via Wi-Fi gateway
                "date": int(time.time() * 1000),
            },
            timeout=25,
        )
        data = resp.json()
        if data.get("errcode"):
            raise RuntimeError(f"TTLock errcode={data.get('errcode')}: {data.get('errmsg')}")
        return data

    def list_lock_records(
        self,
        lock_id: int,
        start_ms: int,
        end_ms: int,
        page_no: int = 1,
        page_size: int = 50,
    ) -> List[Dict[str, Any]]:
        token = self._get_token()
        resp = requests.get(
            f"{TTLOCK_API_BASE}/v3/lockRecord/list",
            params={
                "clientId": TTLOCK_CLIENT_ID,
                "accessToken": token,
                "lockId": lock_id,
                "startDate": start_ms,
                "endDate": end_ms,
                "pageNo": page_no,
                "pageSize": page_size,
                "date": int(time.time() * 1000),
            },
            timeout=25,
        )
        data = resp.json()
        if data.get("errcode"):
            raise RuntimeError(f"TTLock lockRecord errcode={data.get('errcode')}: {data.get('errmsg')}")
        return data.get("list") or []


    def list_keyboard_passcodes(
        self,
        lock_id: int,
        page_no: int = 1,
        page_size: int = 200,
    ) -> List[Dict[str, Any]]:
        token = self._get_token()
        resp = requests.get(
            f"{TTLOCK_API_BASE}/v3/lock/listKeyboardPwd",
            params={
                "clientId": TTLOCK_CLIENT_ID,
                "accessToken": token,
                "lockId": lock_id,
                "pageNo": page_no,
                "pageSize": page_size,
                "date": int(time.time() * 1000),
            },
            timeout=25,
        )
        data = resp.json()
        if data.get("errcode"):
            raise RuntimeError(f"TTLock listKeyboardPwd errcode={data.get('errcode')}: {data.get('errmsg')}")
        return data.get("list") or []

    def delete_keyboard_passcode(self, lock_id: int, keyboard_pwd_id: int) -> Dict[str, Any]:
        token = self._get_token()
        resp = requests.post(
            f"{TTLOCK_API_BASE}/v3/keyboardPwd/delete",
            data={
                "clientId": TTLOCK_CLIENT_ID,
                "accessToken": token,
                "lockId": lock_id,
                "keyboardPwdId": keyboard_pwd_id,
                "deleteType": 2,  # 2 = via Wi-Fi gateway
                "date": int(time.time() * 1000),
            },
            timeout=25,
        )
        data = resp.json()
        if data.get("errcode"):
            raise RuntimeError(f"TTLock delete errcode={data.get('errcode')}: {data.get('errmsg')}")
        return data


ttlock_client = TTLockClient()

def format_ttlock_guest_name(full_name: str) -> str:
    """Из 'Иванов Иван Петрович' возвращает 'Иванов Иван' (без отчества)."""
    parts = [x.strip() for x in (full_name or "").split() if x.strip()]
    if len(parts) >= 2:
        return f"{parts[0]} {parts[1]}"
    return parts[0] if parts else "Гость"


def find_expired_ttlock_passcodes(max_age_hours: int = 24) -> Dict[str, Any]:
    """Ищет только временные коды (type=3), срок действия которых истёк > max_age_hours назад."""
    locks = ttlock_client.list_locks()
    cutoff_ms = int(time.time() * 1000) - max_age_hours * 3600 * 1000
    items: List[Dict[str, Any]] = []
    per_lock: List[Dict[str, Any]] = []
    for lock in locks:
        lock_id = int(lock.get("lockId") or 0)
        lock_alias = str(lock.get("lockAlias") or lock.get("lockName") or lock_id)
        if not lock_id:
            continue
        lock_expired: List[Dict[str, Any]] = []
        for page_no in range(1, 6):
            batch = ttlock_client.list_keyboard_passcodes(lock_id, page_no=page_no, page_size=200)
            if not batch:
                break
            for p in batch:
                pwd_type = int(p.get("keyboardPwdType") or 0)
                end_ms = int(p.get("endDate") or 0)
                pwd_id = int(p.get("keyboardPwdId") or 0)
                # Строго только временные коды (3) с истёкшим endDate
                if pwd_type == 3 and pwd_id and end_ms > 0 and end_ms < cutoff_ms:
                    end_str = datetime.fromtimestamp(end_ms / 1000.0, tz=UFA_TZ).strftime("%d.%m.%Y %H:%M")
                    entry = {
                        "lock_id": lock_id,
                        "lock_alias": lock_alias,
                        "pwd_id": pwd_id,
                        "name": str(p.get("keyboardPwdName") or "без имени"),
                        "end_str": end_str,
                    }
                    lock_expired.append(entry)
                    items.append(entry)
            if len(batch) < 200:
                break
        per_lock.append({"lock_id": lock_id, "lock_alias": lock_alias, "count": len(lock_expired), "samples": lock_expired[:5]})
    return {"items": items, "per_lock": per_lock}

TTLOCK_AUTO_CLEAN_MARKER = DATA_DIR / "ttlock_last_cleanup.txt"


def find_active_or_future_ttlock_passcodes() -> List[Dict[str, Any]]:
    """Ищет только временные коды (type=3), которые ещё действуют или начнутся в будущем."""
    locks = ttlock_client.list_locks()
    now_ms = int(time.time() * 1000)
    items: List[Dict[str, Any]] = []
    for lock in locks:
        lock_id = int(lock.get("lockId") or 0)
        lock_alias = str(lock.get("lockAlias") or lock.get("lockName") or lock_id)
        if not lock_id:
            continue
        for page_no in range(1, 6):
            batch = ttlock_client.list_keyboard_passcodes(lock_id, page_no=page_no, page_size=200)
            if not batch:
                break
            for p in batch:
                pwd_type = int(p.get("keyboardPwdType") or 0)
                end_ms = int(p.get("endDate") or 0)
                pwd_id = int(p.get("keyboardPwdId") or 0)
                if pwd_type == 3 and pwd_id and end_ms >= now_ms:
                    end_str = datetime.fromtimestamp(end_ms / 1000.0, tz=UFA_TZ).strftime("%d.%m %H:%M")
                    items.append({
                        "lock_id": lock_id,
                        "lock_alias": lock_alias,
                        "pwd_id": pwd_id,
                        "name": str(p.get("keyboardPwdName") or "без имени"),
                        "pwd": str(p.get("keyboardPwd") or ""),
                        "end_str": end_str,
                    })
            if len(batch) < 200:
                break
    items.sort(key=lambda x: (x["lock_alias"], x["end_str"]))
    return items


def run_daily_ttlock_cleanup_if_due(bot: Any, now_ufa: datetime) -> None:
    """Раз в сутки (после 04:00 по Уфе) автоматически удаляет временные коды (type=3), истёкшие >24 ч назад."""
    if not TTLOCK_CLIENT_ID:
        return
    if now_ufa.hour < 4:
        return
    today_key = now_ufa.strftime("%Y-%m-%d")
    try:
        if TTLOCK_AUTO_CLEAN_MARKER.exists() and TTLOCK_AUTO_CLEAN_MARKER.read_text(encoding="utf-8").strip() == today_key:
            return
    except Exception:
        pass

    try:
        res = find_expired_ttlock_passcodes(max_age_hours=24)
        items = res["items"]
        deleted = 0
        failed = 0
        for it in items:
            try:
                ttlock_client.delete_keyboard_passcode(it["lock_id"], it["pwd_id"])
                deleted += 1
            except Exception as exc:
                failed += 1
                logger.warning("Автоочистка TTLock: ошибка удаления %s на %s: %s", it["pwd_id"], it["lock_id"], exc)
            time.sleep(0.25)
        try:
            TTLOCK_AUTO_CLEAN_MARKER.parent.mkdir(parents=True, exist_ok=True)
            TTLOCK_AUTO_CLEAN_MARKER.write_text(today_key, encoding="utf-8")
        except Exception:
            pass
        if (deleted > 0 or failed > 0) and ADMIN_USER_ID.isdigit():
            bot.send_message(
                user_id=int(ADMIN_USER_ID),
                text=(
                    f"🧹 Ежедневная автоочистка TTLock ({now_ufa.strftime('%d.%m.%Y')}):\n"
                    f"• Удалено истёкших кодов (>24 ч): {deleted} шт.\n"
                    f"• Ошибок: {failed} шт."
                ),
            )
    except Exception as exc:
        logger.warning("Ошибка в автоочистке TTLock: %s", exc)



def extract_greeting_name(full_name: str) -> str:
    """Из 'Иванов Иван Петрович' возвращает 'Иван Петрович'."""
    parts = [x.strip() for x in (full_name or "").split() if x.strip()]
    if len(parts) >= 3:
        return f"{parts[1]} {parts[2]}"
    if len(parts) == 2:
        return parts[1]
    return parts[0] if parts else "гость"


def build_ttlock_period_ms(checkin_str: str, checkout_str: str, apt_id: str = "") -> tuple[int, int, str, str]:
    ci_dt = parse_date(checkin_str)
    co_dt = parse_date(checkout_str)
    if not ci_dt or not co_dt:
        raise ValueError("Некорректные даты заезда/выезда для TTLock")
    ci_time, co_time = get_apt_times(apt_id)
    ci_h, ci_m = map(int, ci_time.split(":"))
    co_h, co_m = map(int, co_time.split(":"))
    start_dt = ci_dt.replace(hour=ci_h, minute=ci_m, tzinfo=UFA_TZ) - timedelta(minutes=TTLOCK_BEFORE_CHECKIN_MIN)
    end_dt = co_dt.replace(hour=co_h, minute=co_m, tzinfo=UFA_TZ) + timedelta(minutes=TTLOCK_AFTER_CHECKOUT_MIN)
    return (
        int(start_dt.timestamp() * 1000),
        int(end_dt.timestamp() * 1000),
        start_dt.strftime("%d.%m.%Y %H:%M"),
        end_dt.strftime("%d.%m.%Y %H:%M"),
    )


def generate_guest_passcode_for_locks(
    lock_ids: List[int],
    phone: str,
    full_name: str,
    checkin_str: str,
    checkout_str: str,
    apt_id: str = "",
) -> tuple[str, str, str]:
    """Создаёт единый 4-значный код (последние 4 цифры телефона, либо случайный при отказе замка)."""
    digits = re.sub(r"\D", "", phone or "")
    candidates: List[str] = []
    if len(digits) >= 4:
        candidates.append(digits[-4:])
    for _ in range(3):
        rnd = f"{random.randint(1000, 9999)}"
        if rnd not in candidates:
            candidates.append(rnd)

    start_ms, end_ms, start_label, end_label = build_ttlock_period_ms(checkin_str, checkout_str, apt_id=apt_id)
    last_err: Optional[Exception] = None
    for code_candidate in candidates:
        all_ok = True
        for lock_id in lock_ids:
            try:
                ttlock_client.add_period_passcode(
                    lock_id=lock_id,
                    passcode=code_candidate,
                    start_ms=start_ms,
                    end_ms=end_ms,
                    name=f"{format_ttlock_guest_name(full_name)} {checkin_str}",
                )
            except Exception as exc:
                last_err = exc
                logger.warning("Не удалось создать код %s на замке %s: %s", code_candidate, lock_id, exc)
                all_ok = False
                break
        if all_ok:
            return code_candidate, start_label, end_label
    raise RuntimeError(str(last_err or "Не удалось создать код на замке TTLock"))


# ==============================================================================
# ПОИСК КИРИЛЛИЧЕСКОГО ШРИФТА ДЛЯ PDF
# ==============================================================================
def register_cyrillic_fonts() -> tuple[str, str]:
    """Ищет системный TTF-шрифт с поддержкой кириллицы (Windows / Linux / macOS)."""
    candidates = [
        # Windows
        (r"C:\Windows\Fonts\arial.ttf", r"C:\Windows\Fonts\arialbd.ttf"),
        (r"C:\Windows\Fonts\calibri.ttf", r"C:\Windows\Fonts\calibrib.ttf"),
        # Linux
        (
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        ),
        (
            "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
        ),
        # macOS
        (
            "/System/Library/Fonts/Supplemental/Arial.ttf",
            "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
        ),
    ]
    for regular_path, bold_path in candidates:
        if os.path.exists(regular_path):
            pdfmetrics.registerFont(TTFont("DocFont", regular_path))
            if os.path.exists(bold_path):
                pdfmetrics.registerFont(TTFont("DocFont-Bold", bold_path))
                return "DocFont", "DocFont-Bold"
            return "DocFont", "DocFont"
    # Если системных шрифтов нет (например, в Docker-контейнере Bothost), скачиваем DejaVuSans локально
    fonts_dir = Path(__file__).resolve().parent / "fonts"
    fonts_dir.mkdir(parents=True, exist_ok=True)
    reg_local = fonts_dir / "DejaVuSans.ttf"
    bold_local = fonts_dir / "DejaVuSans-Bold.ttf"
    base_url = "https://cdn.jsdelivr.net/npm/dejavu-fonts-ttf@2.37.3/ttf"
    if not reg_local.exists():
        r = requests.get(f"{base_url}/DejaVuSans.ttf", timeout=30)
        r.raise_for_status()
        reg_local.write_bytes(r.content)
    if not bold_local.exists():
        r = requests.get(f"{base_url}/DejaVuSans-Bold.ttf", timeout=30)
        r.raise_for_status()
        bold_local.write_bytes(r.content)
    pdfmetrics.registerFont(TTFont("DocFont", str(reg_local)))
    pdfmetrics.registerFont(TTFont("DocFont-Bold", str(bold_local)))
    return "DocFont", "DocFont-Bold"


FONT_REGULAR, FONT_BOLD = register_cyrillic_fonts()


# ==============================================================================
# ГЕНЕРАЦИЯ ЗАПОЛНЕННОГО PDF-ДОГОВОРА
# ==============================================================================
def build_contract_pdf(data: Dict[str, Any], out_path: Path, signed: bool = False) -> Path:
    """Единый договор для всего бота — делегирует в build_reporting_contract_pdf."""
    payload = dict(data)
    if not payload.get("reporting_total_rub") and payload.get("total_rub"):
        payload["reporting_total_rub"] = payload["total_rub"]
    if not payload.get("reporting_total_rub") and payload.get("price"):
        parsed = parse_total_rubles(str(payload["price"]))
        if parsed:
            payload["reporting_total_rub"] = parsed
    if not payload.get("phone") and payload.get("signed_phone"):
        payload["phone"] = payload["signed_phone"]
    return build_reporting_contract_pdf(payload, out_path, signed=signed)

def _legacy_build_contract_pdf_unused(data: Dict[str, Any], out_path: Path, signed: bool = False) -> Path:
    """Создаёт заполненный PDF-договор найма жилого помещения с правилами проживания."""
    apt = APARTMENTS[data["apt_id"]]
    contract_date = datetime.now().strftime("%d.%m.%Y")

    doc = SimpleDocTemplate(
        str(out_path),
        pagesize=A4,
        leftMargin=16 * mm,
        rightMargin=16 * mm,
        topMargin=14 * mm,
        bottomMargin=14 * mm,
    )

    styles = getSampleStyleSheet()
    title_style = ParagraphStyle(
        "TitleRu",
        parent=styles["Normal"],
        fontName=FONT_BOLD,
        fontSize=12.5,
        leading=15,
        alignment=1,
        spaceAfter=4,
    )
    subtitle_style = ParagraphStyle(
        "SubRu",
        parent=styles["Normal"],
        fontName=FONT_REGULAR,
        fontSize=9.5,
        leading=12,
        alignment=1,
        textColor=colors.HexColor("#444444"),
        spaceAfter=8,
    )
    h_style = ParagraphStyle(
        "HeadingRu",
        parent=styles["Normal"],
        fontName=FONT_BOLD,
        fontSize=10,
        leading=13,
        spaceBefore=6,
        spaceAfter=3,
    )
    p_style = ParagraphStyle(
        "BodyRu",
        parent=styles["Normal"],
        fontName=FONT_REGULAR,
        fontSize=9.2,
        leading=12.2,
        spaceAfter=3,
    )
    table_label = ParagraphStyle(
        "TblLabel",
        parent=p_style,
        fontName=FONT_BOLD,
        fontSize=8.8,
        leading=11,
        spaceAfter=0,
    )
    table_val = ParagraphStyle(
        "TblVal",
        parent=p_style,
        fontName=FONT_REGULAR,
        fontSize=8.8,
        leading=11,
        spaceAfter=0,
    )

    story: List[Any] = []
    story.append(
        Paragraph(
            f"ДОГОВОР КРАТКОСРОЧНОГО НАЙМА ЖИЛОГО ПОМЕЩЕНИЯ ({apt['title']})",
            title_style,
        )
    )
    story.append(Paragraph(f"г. Уфа &nbsp;&nbsp;&nbsp;|&nbsp;&nbsp;&nbsp; {contract_date}", subtitle_style))

    # Таблица основных параметров бронирования
    summary_rows = [
        [
            Paragraph("Наймодатель:", table_label),
            Paragraph(
                f"{LANDLORD['name']}, ИНН {LANDLORD['inn']}, тел. {LANDLORD['phone']}",
                table_val,
            ),
        ],
        [
            Paragraph("Наниматель (Гость):", table_label),
            Paragraph(
                f"{data['full_name']}<br/>Паспорт: {data.get('passport', '—')}",
                table_val,
            ),
        ],
        [
            Paragraph("Объект найма:", table_label),
            Paragraph(f"{apt['address']} ({apt['title']})", table_val),
        ],
        [
            Paragraph("Заезд / Выезд:", table_label),
            Paragraph(
                f"Заезд: {data['checkin_date']} с {get_apt_times(data.get('apt_id', ''))[0]} &nbsp;|&nbsp; "
                f"Выезд: {data['checkout_date']} до {get_apt_times(data.get('apt_id', ''))[1]}",
                table_val,
            ),
        ],
        [
            Paragraph("Сервис бронирования:", table_label),
            Paragraph(data["booking_source"], table_val),
        ],
        [
            Paragraph("Стоимость проживания:", table_label),
            Paragraph(f"{data['price']} руб.", table_val),
        ],
    ]

    summary_table = Table(summary_rows, colWidths=[48 * mm, 130 * mm])
    summary_table.setStyle(
        TableStyle(
            [
                ("BACKGROUND", (0, 0), (0, -1), colors.HexColor("#F3F5F8")),
                ("GRID", (0, 0), (-1, -1), 0.5, colors.HexColor("#CBD5E1")),
                ("VALIGN", (0, 0), (-1, -1), "TOP"),
                ("TOPPADDING", (0, 0), (-1, -1), 4),
                ("BOTTOMPADDING", (0, 0), (-1, -1), 4),
                ("LEFTPADDING", (0, 0), (-1, -1), 6),
                ("RIGHTPADDING", (0, 0), (-1, -1), 6),
            ]
        )
    )
    story.append(summary_table)
    story.append(Spacer(1, 5))

    sections = [
        (
            "1. ПРЕДМЕТ ДОГОВОРА И СРОК НАЙМА",
            [
                f"1.1. Наймодатель предоставляет Нанимателю за плату во временное владение и пользование "
                f"для временного проживания жилое помещение, расположенное по адресу: {apt['address']} "
                f"(далее — «Квартира»), а Наниматель обязуется своевременно вносить плату и соблюдать условия договора.",
                f"1.2. Срок найма: с {data['checkin_date']} (время заезда с {get_apt_times(data.get('apt_id', ''))[0]}) "
                f"по {data['checkout_date']} (расчётный час выезда до {get_apt_times(data.get('apt_id', ''))[1]}).",
                "1.3. Ранний заезд и поздний выезд согласовываются с Наймодателем заранее при наличии возможности.",
            ],
        ),
        (
            "2. ПОРЯДОК РАСЧЁТОВ",
            [
                f"2.1. Общая стоимость проживания за весь период найма по бронированию через сервис "
                f"«{data['booking_source']}» составляет {data['price']} рублей.",
                "2.2. Оплата производится в порядке и сроки, предусмотренные условиями бронирования. "
                "При необходимости Наймодатель вправе запросить страховой депозит за сохранность имущества, "
                "который возвращается после выезда и проверки квартиры.",
            ],
        ),
        (
            "3. ПРАВА, ОБЯЗАННОСТИ И ПРАВИЛА ПРОЖИВАНИЯ",
            [
                "3.1. Наниматель обязуется использовать Квартиру исключительно для личного проживания, "
                "поддерживать чистоту и бережно относиться к мебели, бытовой технике и отделке.",
                "3.2. В Квартире и на балконе строго запрещено: курение сигарет, вейпов, кальянов и любых "
                "дымных/паровых устройств; проведение вечеринок, шумных мероприятий и распитие спиртных напитков "
                "с нарушением тишины; проживание с животными без предварительного письменного согласования.",
                "3.3. Наниматель обязан соблюдать режим тишины с 23:00 до 08:00, а также не допускать в Квартиру "
                "посторонних лиц сверх согласованного при бронировании количества гостей.",
                "3.4. При выезде Наниматель обязуется выключить свет, воду, электроприборы, закрыть окна и входную дверь.",
            ],
        ),
        (
            "4. ОТВЕТСТВЕННОСТЬ СТОРОН И ЗАКЛЮЧИТЕЛЬНЫЕ ПОЛОЖЕНИЯ",
            [
                "4.1. Наниматель несёт материальную ответственность за ущерб, причинённый Квартире, имуществу "
                "или общедомовому имуществу по вине Нанимателя или приглашённых им лиц.",
                "4.2. При грубом нарушении правил проживания (курение, шум в ночное время, вечеринки, превышение "
                "числа гостей) Наймодатель вправе досрочно расторгнуть договор без возврата оплаты за неиспользованные сутки.",
                (
                    "4.3. Настоящий договор составлен в электронной форме и подписан Нанимателем простой электронной "
                    "подписью (ПЭП) в мессенджере MAX с подтверждением номера телефона."
                    if signed
                    else "4.3. Настоящий договор составлен в электронной форме и подтверждается Нанимателем в мессенджере MAX "
                    "путём передачи данных и нажатия кнопки подтверждения / заселения в Квартиру."
                ),
                "4.4. Настоящий договор является акцептом публичной оферты Наймодателя. Наниматель подтверждает "
                "согласие на обработку персональных данных (ФИО, серия и номер паспорта, "
                "контактный телефон) в соответствии с ФЗ № 152-ФЗ «О персональных данных» в целях заключения "
                "и исполнения договора найма и идентификации при заселении.",
            ],
        ),
    ]

    for heading, paragraphs in sections:
        story.append(Paragraph(heading, h_style))
        for item in paragraphs:
            story.append(Paragraph(item, p_style))

    story.append(Spacer(1, 8))
    sign_table = Table(
        [
            [
                Paragraph(
                    f"<b>НАЙМОДАТЕЛЬ:</b><br/>{LANDLORD['short_name']}<br/>"
                    f"ИНН {LANDLORD['inn']}<br/>Тел.: {LANDLORD['phone']}"
                    + ("<br/><br/>Подпись: ________________ / Канунников В.С. /" if signed else ""),
                    table_val,
                ),
                Paragraph(
                    (
                        f"<b>НАНИМАТЕЛЬ:</b><br/>{data['full_name']}<br/>"
                        f"Паспорт: {data.get('passport', '—')}<br/>"
                        f"Тел.: {data.get('signed_phone', '—')}<br/>"
                        f"Подписано ПЭП в MAX: {data.get('signed_at', contract_date)}"
                        if signed
                        else f"<b>НАНИМАТЕЛЬ:</b><br/>{data['full_name']}<br/>"
                        f"Паспорт: {data.get('passport', '—')}<br/>"
                        f"Бронирование: {data['booking_source']}<br/>"
                        f"Дата составления: {contract_date}"
                    ),
                    table_val,
                ),
            ]
        ],
        colWidths=[89 * mm, 89 * mm],
    )
    sign_table.setStyle(
        TableStyle(
            [
                ("BOX", (0, 0), (-1, -1), 0.5, colors.HexColor("#CBD5E1")),
                ("INNERGRID", (0, 0), (-1, -1), 0.5, colors.HexColor("#CBD5E1")),
                ("VALIGN", (0, 0), (-1, -1), "TOP"),
                ("TOPPADDING", (0, 0), (-1, -1), 6),
                ("BOTTOMPADDING", (0, 0), (-1, -1), 22 if signed else 6),
                ("LEFTPADDING", (0, 0), (-1, -1), 8),
                ("RIGHTPADDING", (0, 0), (-1, -1), 8),
            ]
        )
    )
    story.append(sign_table)
    if signed:
        from reportlab.platypus import Flowable as _RegFlowable
        class _RegContractStamp(_RegFlowable):
            def __init__(self):
                super().__init__()
                self.width = 0
                self.height = 0
            def draw(self):
                stamp_path = _find_reporting_asset("stamp.png")
                sig_path = _find_reporting_asset("signature.png")
                if stamp_path:
                    try:
                        self.canv.drawImage(str(stamp_path), 49 * mm, 1 * mm, width=29 * mm, height=29 * mm, mask="auto", preserveAspectRatio=True)
                    except Exception:
                        pass
                if sig_path:
                    try:
                        self.canv.drawImage(str(sig_path), 19 * mm, 6 * mm, width=26 * mm, height=11 * mm, mask="auto", preserveAspectRatio=True)
                    except Exception:
                        pass
        story.append(_RegContractStamp())

    if signed:
        story.append(Spacer(1, 6))
        stamp_style = ParagraphStyle(
            "StampStyle",
            parent=table_val,
            fontSize=8.3,
            leading=10.5,
            textColor=colors.HexColor("#14532D"),
        )
        stamp_table = Table(
            [
                [
                    Paragraph(
                        f"<b>ШТАМП ПРОСТОЙ ЭЛЕКТРОННОЙ ПОДПИСИ (ПЭП)</b><br/>"
                        f"Подписант: {data['full_name']} &nbsp;|&nbsp; "
                        f"Телефон (подтверждён в MAX): {data.get('signed_phone', '—')}<br/>"
                        f"ID пользователя MAX: {data.get('signed_user_id', '—')} &nbsp;|&nbsp; "
                        f"Дата и время подписания: {data.get('signed_at', '')}<br/>"
                        f"Акцепт оферты и согласие на ПДн (152-ФЗ): {data.get('consent_accepted_at', data.get('signed_at', ''))}",
                        stamp_style,
                    )
                ]
            ],
            colWidths=[178 * mm],
        )
        stamp_table.setStyle(
            TableStyle(
                [
                    ("BACKGROUND", (0, 0), (-1, -1), colors.HexColor("#F0FDF4")),
                    ("BOX", (0, 0), (-1, -1), 0.8, colors.HexColor("#16A34A")),
                    ("TOPPADDING", (0, 0), (-1, -1), 5),
                    ("BOTTOMPADDING", (0, 0), (-1, -1), 5),
                    ("LEFTPADDING", (0, 0), (-1, -1), 8),
                    ("RIGHTPADDING", (0, 0), (-1, -1), 8),
                ]
            )
        )
        story.append(stamp_table)

    doc.build(story)
    return out_path


# ==============================================================================
# КЛИЕНТ MAX BOT API (platform-api2.max.ru)
# ==============================================================================
class MaxBotClient:
    def __init__(self, token: str):
        self.token = token
        self.session = requests.Session()
        self.session.verify = VERIFY_SSL
        if not VERIFY_SSL:
            urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
        self.session.headers.update({"Authorization": token})

    def get_updates(self, marker: Optional[int] = None, timeout: int = 30) -> Dict[str, Any]:
        params: Dict[str, Any] = {"timeout": timeout, "limit": 100}
        if marker is not None:
            params["marker"] = marker
        resp = self.session.get(f"{API_BASE}/updates", params=params, timeout=timeout + 10)
        resp.raise_for_status()
        return resp.json()

    def send_message(
        self,
        user_id: int,
        text: str,
        buttons: Optional[List[List[Dict[str, str]]]] = None,
        file_token: Optional[str] = None,
        media_type: str = "file",
    ) -> Dict[str, Any]:
        attachments: List[Dict[str, Any]] = []
        if file_token:
            attachments.append({"type": media_type, "payload": {"token": file_token}})
        if buttons:
            attachments.append({"type": "inline_keyboard", "payload": {"buttons": buttons}})

        body: Dict[str, Any] = {"text": text}
        if attachments:
            body["attachments"] = attachments

        resp = self.session.post(
            f"{API_BASE}/messages",
            params={"user_id": user_id},
            json=body,
            timeout=20,
        )
        resp.raise_for_status()
        return resp.json()

    def answer_callback(self, callback_id: str, notification: str = "Принято") -> None:
        body: Dict[str, Any] = {}
        if notification:
            body["notification"] = notification
        resp = self.session.post(
            f"{API_BASE}/answers",
            params={"callback_id": callback_id},
            json=body,
            timeout=15,
        )
        if not resp.ok:
            logger.warning("Ошибка ответа на callback %s: %s", callback_id, resp.text)

    def upload_image(self, file_path: Path) -> str:
        up_req = self.session.post(f"{API_BASE}/uploads", params={"type": "image"}, timeout=20)
        up_req.raise_for_status()
        upload_url = up_req.json()["url"]
        mime = "image/png" if file_path.suffix.lower() == ".png" else "image/jpeg"
        with open(file_path, "rb") as f:
            up_res = requests.post(
                upload_url,
                files={"data": (file_path.name, f, mime)},
                timeout=60,
                verify=VERIFY_SSL,
            )
        up_res.raise_for_status()
        data = up_res.json()
        # MAX возвращает photos: {key: {"token": "..."}} для изображений
        photos = data.get("photos")
        if isinstance(photos, dict):
            for meta in photos.values():
                if isinstance(meta, dict) and meta.get("token"):
                    return meta["token"]
        token = data.get("token")
        if not token:
            raise RuntimeError(f"Не удалось получить token изображения: {up_res.text}")
        return token

    def upload_file(self, file_path: Path) -> str:
        # Шаг 1: получаем URL для загрузки
        up_req = self.session.post(f"{API_BASE}/uploads", params={"type": "file"}, timeout=20)
        up_req.raise_for_status()
        upload_url = up_req.json()["url"]

        # Шаг 2: загружаем файл multipart/form-data
        with open(file_path, "rb") as f:
            up_res = requests.post(
                upload_url,
                files={"data": (file_path.name, f, "application/pdf")},
                timeout=60,
                verify=VERIFY_SSL,
            )
        up_res.raise_for_status()
        token = up_res.json().get("token")
        if not token:
            raise RuntimeError(f"Не удалось получить token файла: {up_res.text}")
        return token

    def send_pdf_with_retry(
        self,
        user_id: int,
        text: str,
        file_path: Path,
        buttons: Optional[List[List[Dict[str, str]]]] = None,
    ) -> None:
        token = self.upload_file(file_path)
        # MAX обрабатывает загруженный файл асинхронно; делаем паузу и повторы при attachment.not.ready
        for delay in (1.5, 2.5, 4.0, 6.0):
            time.sleep(delay)
            try:
                self.send_message(user_id=user_id, text=text, buttons=buttons, file_token=token)
                return
            except requests.HTTPError as exc:
                err_text = exc.response.text if exc.response is not None else str(exc)
                if "attachment.not.ready" in err_text:
                    logger.info("Файл ещё обрабатывается на сервере MAX, повтор через %.1f с...", delay)
                    continue
                raise
        raise RuntimeError("Не удалось отправить PDF после нескольких попыток (attachment.not.ready).")


# ==============================================================================
# ЛОГИКА СЦЕНАРИЯ ЗАПОЛНЕНИЯ ДОГОВОРА
# ==============================================================================
def parse_date(raw_text: str) -> Optional[datetime]:
    """Парсит дату в формате ДД.ММ.ГГГГ (или Д.М.ГГГГ, с точкой/слешем/дефисом)."""
    cleaned = raw_text.strip().replace("/", ".").replace("-", ".")
    match = re.match(r"^(\d{1,2})\.(\d{1,2})\.(\d{2,4})$", cleaned)
    if not match:
        return None
    day, month, year = int(match.group(1)), int(match.group(2)), int(match.group(3))
    if year < 100:
        year += 2000
    try:
        return datetime(year, month, day)
    except ValueError:
        return None


def get_collage_token(bot: MaxBotClient) -> Optional[str]:
    global _COLLAGE_TOKEN_CACHE
    if _COLLAGE_TOKEN_CACHE:
        return _COLLAGE_TOKEN_CACHE
    if not COLLAGE_PATH.exists():
        return None
    try:
        _COLLAGE_TOKEN_CACHE = bot.upload_image(COLLAGE_PATH)
        return _COLLAGE_TOKEN_CACHE
    except Exception as exc:
        logger.warning("Не удалось загрузить коллаж квартир: %s", exc)
        return None


def start_apartment_menu(bot: MaxBotClient, user_id: int, first_name: str = "", edit_mode: bool = False) -> None:
    if edit_mode and user_id in USER_SESSIONS:
        USER_SESSIONS[user_id]["step"] = "choose_apt"
    else:
        USER_SESSIONS[user_id] = {"step": "choose_apt", "edit_mode": False}
    greeting = f"Здравствуйте{', ' + first_name if first_name else ''}!"
    prompt_text = (
        "Выберите новую квартиру:"
        if edit_mode
        else f"{greeting}\n\nВыберите вашу квартиру по фото ниже, чтобы оформить договор и получить инструкцию по заселению:"
    )
    btn_labels = {
        "1": "1. Жквартира (Пархоменко, 156Ж)",
        "2": "2. Жстудия (Пархоменко, 156Ж)",
        "3": "3. Grand&Grand (Ибрагимова, 90/2)",
        "4": "4. Черника (Пархоменко, 156А)",
        "5": "5. Оливка (Пархоменко, 156А)",
    }
    buttons = [
        [{"type": "callback", "text": btn_labels.get(apt_id, apt["title"]), "payload": f"apt:{apt_id}"}]
        for apt_id, apt in APARTMENTS.items()
    ]
    if not edit_mode:
        buttons.append([
            {"type": "callback", "text": "🎭 Афиша Уфы", "payload": "afisha:view:0"},
            {"type": "callback", "text": "🍽 Где поесть", "payload": "nearby:view:0"},
        ])
        buttons.append([
            {"type": "callback", "text": "🛒 Продукты", "payload": "groceries:view:0"},
            {"type": "callback", "text": "📸 Достопримечательности", "payload": "sights:view:0"},
        ])
        buttons.append([{"type": "callback", "text": "💬 Задать вопрос администратору", "payload": "guest:ask_admin:0"}])
    collage_token = None if edit_mode else get_collage_token(bot)
    if collage_token:
        for delay in (0.0, 1.5, 3.0):
            if delay:
                time.sleep(delay)
            try:
                bot.send_message(
                    user_id=user_id,
                    text=prompt_text,
                    buttons=buttons,
                    file_token=collage_token,
                    media_type="image",
                )
                return
            except requests.HTTPError as exc:
                err_text = exc.response.text if exc.response is not None else str(exc)
                if "attachment.not.ready" in err_text:
                    continue
                logger.warning("Не удалось отправить коллаж: %s", err_text)
                break
    bot.send_message(user_id=user_id, text=prompt_text, buttons=buttons)


OFFER_FULL_TEXT = (
    "ПУБЛИЧНАЯ ОФЕРТА И СОГЛАСИЕ НА ОБРАБОТКУ ПЕРСОНАЛЬНЫХ ДАННЫХ\n\n"
    f"1. Оператор ПДн и Наймодатель: {LANDLORD['name']}, ИНН {LANDLORD['inn']}, тел. {LANDLORD['phone']}.\n"
    "2. Предмет оферты: заключение договора краткосрочного найма жилого помещения на условиях, "
    "указанных в формируемом договоре (время заезда и выезда указаны в договоре, запрет курения и вечеринок, "
    "режим тишины с 23:00 до 08:00). Акцептом оферты является нажатие кнопки согласия и подписание договора ПЭП в MAX.\n"
    "3. Персональные данные: ФИО, серия и номер паспорта, номер телефона, "
    "даты заезда/выезда и ID пользователя MAX.\n"
    "4. Цель обработки (ст. 6 и ст. 9 ФЗ № 152-ФЗ): идентификация Нанимателя при заселении, "
    "заключение и исполнение договора краткосрочного найма жилого помещения.\n"
    "5. Срок и отзыв: данные обрабатываются до полного исполнения обязательств по договору и окончания "
    "проживания. Согласие может быть отозвано путём обращения к Наймодателю по телефону или в мессенджере MAX."
)


def show_offer_and_consent(bot: MaxBotClient, user_id: int, apt_id: str) -> None:
    apt = APARTMENTS[apt_id]
    USER_SESSIONS[user_id] = {"step": "consent", "apt_id": apt_id, "edit_mode": False}
    buttons = [
        [{"type": "callback", "text": "Принимаю оферту и согласие", "payload": "consent:accept"}],
        [{"type": "callback", "text": "Полный текст оферты и ПДн", "payload": "consent:full"}],
    ]
    bot.send_message(
        user_id=user_id,
        text=(
            f"Выбрана квартира: {apt['title']} ({apt['address']}).\n\n"
            "Перед заполнением данных подтвердите, пожалуйста, принятие публичной оферты на краткосрочный найм "
            f"и согласие на обработку персональных данных (ФИО, серия и номер паспорта, телефон) оператором "
            f"{LANDLORD['short_name']} (ИНН {LANDLORD['inn']}) в соответствии с ФЗ № 152-ФЗ."
        ),
        buttons=buttons,
    )


def ask_full_name(bot: MaxBotClient, user_id: int, apt_id: str, consent_accepted_at: str = "") -> None:
    USER_SESSIONS[user_id] = {
        "step": "full_name",
        "apt_id": apt_id,
        "edit_mode": False,
        "consent_accepted_at": consent_accepted_at,
    }
    bot.send_message(
        user_id=user_id,
        text="Шаг 1 из 8. Введите ваши ФИО полностью (например: Иванов Иван Иванович):",
    )


def show_booking_source_buttons(bot: MaxBotClient, user_id: int, is_edit: bool = False) -> None:
    buttons = [
        [{"type": "callback", "text": src, "payload": f"src:{src}"}]
        for src in BOOKING_SOURCES
    ]
    prefix_txt = "Выберите сервис бронирования (или напишите его название):" if is_edit else "Шаг 6 из 8. Выберите сервис, через который вы бронировали квартиру (или напишите его название):"
    bot.send_message(user_id=user_id, text=prefix_txt, buttons=buttons)


def show_confirmation(bot: MaxBotClient, user_id: int, session: Dict[str, Any]) -> None:
    apt = APARTMENTS[session["apt_id"]]
    session["step"] = "confirm"
    session["edit_mode"] = False
    summary = (
        "Проверьте, пожалуйста, данные для договора:\n\n"
        f"• Квартира: {apt['title']} ({apt['address']})\n"
        f"• ФИО гостя: {session['full_name']}\n"
        f"• Паспорт: {session.get('passport', '—')}\n"
        f"• Ваучер брони: {'бронь напрямую' if session.get('direct_booking') else ('прикреплён' if session.get('passport_photo_token') else 'не прикреплён')}\n"
        f"• Дата заезда: {session['checkin_date']} (с {get_apt_times(session['apt_id'])[0]})\n"
        f"• Дата выезда: {session['checkout_date']} (до {get_apt_times(session['apt_id'])[1]})\n"
        f"• Сервис бронирования: {session['booking_source']}\n"
        f"• Стоимость проживания: {session['price']} руб.\n"
        f"• E-mail: {session.get('email') or 'не указан'}"
    )
    buttons = [
        [{"type": "callback", "text": "Сформировать договор PDF", "payload": "confirm:yes"}],
        [
            {"type": "callback", "text": "Изменить поле", "payload": "confirm:edit_menu"},
            {"type": "callback", "text": "Заполнить заново", "payload": "confirm:restart"},
        ],
    ]
    bot.send_message(user_id=user_id, text=summary, buttons=buttons)


def show_edit_menu(bot: MaxBotClient, user_id: int) -> None:
    buttons = [
        [
            {"type": "callback", "text": "Квартира", "payload": "edit:apt"},
            {"type": "callback", "text": "ФИО", "payload": "edit:full_name"},
        ],
        [
            {"type": "callback", "text": "Паспорт", "payload": "edit:passport"},
            {"type": "callback", "text": "Стоимость", "payload": "edit:price"},
        ],
        [
            {"type": "callback", "text": "Дата заезда", "payload": "edit:checkin_date"},
            {"type": "callback", "text": "Дата выезда", "payload": "edit:checkout_date"},
        ],
        [
            {"type": "callback", "text": "Сервис", "payload": "edit:booking_source"},
            {"type": "callback", "text": "Ваучер брони", "payload": "edit:passport_photo"},
        ],
        [{"type": "callback", "text": "E-mail", "payload": "edit:email"}],
        [{"type": "callback", "text": "Назад к проверке", "payload": "edit:back"}],
    ]
    bot.send_message(user_id=user_id, text="Какое поле нужно исправить?", buttons=buttons)


def normalize_price(raw_text: str) -> Optional[str]:
    digits = re.sub(r"[^\d.,]", "", raw_text).replace(",", ".")
    if not digits:
        return None
    try:
        val = float(digits)
        if val <= 0:
            return None
        return f"{int(val):,}".replace(",", " ") if val.is_integer() else f"{val:,.2f}".replace(",", " ")
    except ValueError:
        return None


def finalize_contract(bot: MaxBotClient, user_id: int, session: Dict[str, Any]) -> None:
    bot.send_message(user_id=user_id, text="Формирую проект договора в формате PDF, подождите пару секунд...")
    safe_name = re.sub(r"[^А-Яа-яA-Za-z0-9_-]+", "_", session["full_name"]).strip("_")[:40]
    filename = f"dogovor_kv{session['apt_id']}_{safe_name}_{int(time.time())}.pdf"
    pdf_path = OUTPUT_DIR / filename

    build_contract_pdf(session, pdf_path, signed=False)
    sign_buttons = [
        [{"type": "request_contact", "text": "Подписать (подтвердить номер)"}],
        [{"type": "callback", "text": "Изменить данные", "payload": "confirm:edit_menu"}],
    ]
    bot.send_pdf_with_retry(
        user_id=user_id,
        text=(
            "Проект договора готов! Пожалуйста, откройте и проверьте документ.\n\n"
            "Чтобы подписать договор простой электронной подписью и отправить его администратору на проверку, "
            "нажмите кнопку «Подписать (подтвердить номер)» ниже:"
        ),
        file_path=pdf_path,
        buttons=sign_buttons,
    )
    session["step"] = "awaiting_signature"


def complete_signature(bot: MaxBotClient, user_id: int, session: Dict[str, Any], phone: str) -> None:
    session["signed_phone"] = phone
    session["signed_user_id"] = str(user_id)
    now_ufa = datetime.now(UFA_TZ)
    session["signed_at"] = now_ufa.strftime("%d.%m.%Y %H:%M:%S")

    bot.send_message(user_id=user_id, text="Фиксирую электронную подпись и отправляю договор администратору...")
    safe_name = re.sub(r"[^А-Яа-яЁёA-Za-z0-9_-]+", "_", session["full_name"]).strip("_")[:40]
    apt_title_raw = APARTMENTS.get(session["apt_id"], {}).get("title", f"kv{session['apt_id']}")
    safe_apt = re.sub(r"[^А-Яа-яЁёA-Za-z0-9&-]+", "_", apt_title_raw).strip("_")[:25]
    month_dir = CONTRACTS_DIR / now_ufa.strftime("%Y-%m")
    month_dir.mkdir(parents=True, exist_ok=True)
    filename = f"{now_ufa:%Y-%m-%d}_{safe_apt}_{safe_name}_{now_ufa:%H%M}.pdf"
    signed_pdf_path = month_dir / filename

    build_contract_pdf(session, signed_pdf_path, signed=True)
    bot.send_pdf_with_retry(
        user_id=user_id,
        text=(
            "Договор подписан простой электронной подписью и отправлен администратору на проверку!\n"
            "Как только администратор подтвердит договор, вам придёт уведомление в этот чат."
        ),
        file_path=signed_pdf_path,
    )

    if ADMIN_USER_ID.isdigit():
        apt = APARTMENTS[session["apt_id"]]
        admin_text = (
            f"Подписанный договор на проверку:\n"
            f"• Квартира: {apt['title']} ({apt['address']})\n"
            f"• ФИО: {session['full_name']}\n"
            f"• Паспорт: {session.get('passport', '—')}\n"
            f"• Телефон: {phone}\n"
            f"• E-mail: {session.get('email') or '—'}\n"
            f"• Даты: {session['checkin_date']} — {session['checkout_date']}\n"
            f"• Сервис: {session['booking_source']} | Сумма: {session['price']} руб.\n"
            f"• Подписан ПЭП: {session['signed_at']}"
        )
        admin_buttons = [
            [{"type": "callback", "text": "💳 Запросить оплату", "payload": f"admin:req_pay:{user_id}"}],
            [
                {"type": "callback", "text": "✅ Одобрить договор", "payload": f"admin:approve:{user_id}"},
                {"type": "callback", "text": "❌ Отклонить", "payload": f"admin:reject:{user_id}"},
            ],
            [
                {"type": "callback", "text": "📑 Отчётные док-ты: ДА", "payload": f"admin:docs_yes:{user_id}"},
                {"type": "callback", "text": "Отчётные док-ты: НЕТ", "payload": f"admin:docs_no:{user_id}"},
            ],
        ]
        try:
            if session.get("passport_photo_token"):
                bot.send_message(
                    user_id=int(ADMIN_USER_ID),
                    text=f"Скриншот ваучера брони: {session['full_name']}",
                    file_token=session["passport_photo_token"],
                    media_type=session.get("passport_photo_type", "image"),
                )
            bot.send_pdf_with_retry(
                user_id=int(ADMIN_USER_ID),
                text=admin_text,
                file_path=signed_pdf_path,
                buttons=admin_buttons,
            )
        except Exception as exc:
            logger.warning("Не удалось отправить подписанный договор администратору: %s", exc)

    PENDING_APPROVALS[user_id] = {
        "apt_id": session["apt_id"],
        "full_name": session["full_name"],
        "passport": session.get("passport", ""),
        "signed_at": session.get("signed_at", ""),
        "phone": phone,
        "checkin_date": session["checkin_date"],
        "checkout_date": session["checkout_date"],
        "booking_source": session.get("booking_source", ""),
        "email": session.get("email", ""),
    }
    try:
        append_guest_to_excel({
            "signed_at": session.get("signed_at", ""),
            "full_name": session.get("full_name", ""),
            "checkin_date": session.get("checkin_date", ""),
            "checkout_date": session.get("checkout_date", ""),
            "price": session.get("price", ""),
            "phone": phone,
            "email": session.get("email", ""),
            "apt_title": apt.get("title", ""),
            "booking_source": session.get("booking_source", ""),
        })
    except Exception as exc:
        logger.warning("Не удалось записать гостя в Excel: %s", exc)
    USER_SESSIONS.pop(user_id, None)


def send_guest_welcome_menu(bot: MaxBotClient, guest_id: int, apt_id: str, info: Dict[str, Any]) -> None:
    """Отправляет приветственное сообщение и основное меню кнопок после входа гостя в квартиру."""
    apt_title = APARTMENTS.get(apt_id, {}).get("title", "квартиру")
    _, co_t = get_apt_times(apt_id)
    greeting = extract_greeting_name(info.get("full_name", ""))
    name_part = f", {greeting}" if greeting else ""
    welcome_text = (
        f"🏠 Добро пожаловать в «{apt_title}»{name_part}!\n"
        "Рады, что вы успешно заселились — располагайтесь и отдыхайте! ✨\n\n"
        "Ниже собрали всё полезное на время проживания: Wi-Fi, парковка, техника, "
        "мусорные контейнеры, продукты, доп. услуги, афиша, места рядом и связь с администратором.\n\n"
        f"Когда освободите квартиру, пожалуйста, нажмите «✅ Я выехал» (выезд до {co_t})."
    )
    buttons: List[List[Dict[str, str]]] = []
    buttons.extend(build_guest_faq_rows(apt_id))
    buttons.append([{"type": "callback", "text": "✅ Я выехал", "payload": f"guest:checkout:{apt_id}"}])
    buttons.append([{"type": "callback", "text": "💬 Задать вопрос администратору", "payload": f"guest:ask_admin:{apt_id}"}])
    bot.send_message(user_id=guest_id, text=welcome_text, buttons=buttons)


def ttlock_unlock_watcher_loop(bot: MaxBotClient) -> None:
    """Раз в 40 сек проверяет журнал открытий TTLock и шлёт приветствие + меню после входа по коду."""
    while True:
        time.sleep(40)
        if not ttlock_client.is_configured:
            continue
        try:
            bookings = load_bookings()
            now_ms = int(time.time() * 1000)
            changed = False
            for guest_id_str, rec in list(bookings.items()):
                if not isinstance(rec, dict):
                    continue
                if rec.get("welcome_sent") or rec.get("checked_out"):
                    continue
                passcode = str(rec.get("ttlock_passcode") or "").strip()
                lock_ids = rec.get("ttlock_lock_ids") or []
                if not passcode or not lock_ids:
                    continue
                approved_ts = float(rec.get("approved_ts") or 0)
                if not approved_ts or time.time() - approved_ts > 7 * 24 * 3600:
                    continue
                apt_door_lock_id = int(lock_ids[-1])
                start_ms = int((approved_ts - 300) * 1000)
                try:
                    records = ttlock_client.list_lock_records(apt_door_lock_id, start_ms=start_ms, end_ms=now_ms, page_size=50)
                except Exception as exc:
                    logger.warning("TTLock lockRecord ошибка (lock_id=%s): %s", apt_door_lock_id, exc)
                    continue
                matched = False
                for r in records:
                    if not isinstance(r, dict):
                        continue
                    r_pwd = str(r.get("keyboardPwd") or "").strip()
                    r_type = r.get("recordType")
                    r_ok = r.get("success", 1)
                    if r_pwd == passcode and r_type == 4 and r_ok == 1:
                        matched = True
                        break
                if matched:
                    guest_id = int(guest_id_str)
                    apt_id = str(rec.get("apt_id") or "")
                    try:
                        send_guest_welcome_menu(bot, guest_id, apt_id, rec)
                        rec["welcome_sent"] = True
                        rec["welcome_sent_at"] = datetime.now(UFA_TZ).strftime("%d.%m.%Y %H:%M")
                        changed = True
                        apt_title = APARTMENTS.get(apt_id, {}).get("title", apt_id)
                        notify_txt = (
                            f"🔑 Гость {rec.get('full_name', '')} открыл дверь кодом в «{apt_title}» — "
                            "отправил приветственное сообщение и основное меню."
                        )
                        logger.info(notify_txt)
                        if ADMIN_USER_ID.isdigit():
                            bot.send_message(user_id=int(ADMIN_USER_ID), text=notify_txt)
                    except Exception as exc:
                        logger.warning("Не удалось отправить приветствие гостю %s: %s", guest_id, exc)
            if changed:
                save_bookings(bookings)
        except Exception as exc:
            logger.warning("Ошибка в цикле отслеживания TTLock: %s", exc)


def handle_update(bot: MaxBotClient, upd: Dict[str, Any]) -> None:
    upd_type = upd.get("update_type")

    # 1. Запуск бота (в том числе по диплинку ?start=apt_1)
    if upd_type == "bot_started":
        user = upd.get("user") or {}
        user_id = user.get("user_id")
        if not user_id:
            return
        logger.info("Запуск бота от user_id=%s (%s)", user_id, user.get("first_name", ""))
        payload = (upd.get("payload") or "").strip()
        match = re.match(r"^(?:apt_)?([1-5])$", payload)
        if match:
            show_offer_and_consent(bot, user_id, match.group(1))
        else:
            start_apartment_menu(bot, user_id, user.get("first_name", ""))
        return

    # 2. Нажатие на inline-кнопку
    if upd_type == "message_callback":
        cb = upd.get("callback") or {}
        callback_id = cb.get("callback_id")
        payload = cb.get("payload", "")
        user_id = (cb.get("user") or {}).get("user_id")
        if callback_id:
            bot.answer_callback(callback_id)
        if not user_id:
            return

        session = USER_SESSIONS.get(user_id)

        if payload.startswith("apt:"):
            apt_id = payload.split(":", 1)[1]
            if apt_id in APARTMENTS:
                if session and session.get("edit_mode"):
                    session["apt_id"] = apt_id
                    show_confirmation(bot, user_id, session)
                else:
                    show_offer_and_consent(bot, user_id, apt_id)
        elif payload == "consent:full":
            if session and session.get("step") == "consent":
                bot.send_message(
                    user_id=user_id,
                    text=OFFER_FULL_TEXT,
                    buttons=[[{"type": "callback", "text": "Принимаю оферту и согласие", "payload": "consent:accept"}]],
                )
        elif payload == "consent:accept":
            if session and session.get("step") == "consent":
                accepted_at = datetime.now().strftime("%d.%m.%Y %H:%M:%S")
                ask_full_name(bot, user_id, session["apt_id"], consent_accepted_at=accepted_at)
        elif payload.startswith("src:"):
            if session and session.get("step") == "booking_source":
                chosen_source = payload.split(":", 1)[1]
                if chosen_source == "Другой сервис":
                    bot.send_message(
                        user_id=user_id,
                        text="Напишите, пожалуйста, название сервиса, через который вы бронировали квартиру:",
                    )
                    return
                session["booking_source"] = chosen_source
                if session.get("edit_mode"):
                    show_confirmation(bot, user_id, session)
                else:
                    session["step"] = "price"
                    bot.send_message(
                        user_id=user_id,
                        text="Шаг 7 из 8. Укажите общую стоимость проживания в рублях (как в сервисе бронирования, например: 12000):",
                    )
        elif payload.startswith("admin:approve:"):
            guest_id_str = payload.split(":", 2)[2]
            if guest_id_str.isdigit():
                guest_id = int(guest_id_str)
                GUEST_AWAITING_PAYMENT.pop(guest_id, None)
                info = PENDING_APPROVALS.pop(guest_id, None)
                if info:
                    greeting = extract_greeting_name(info.get("full_name", ""))
                    apt_id = info.get("apt_id", "")
                    msg_lines = [f"Здравствуйте, {greeting}! Ваш договор одобрен. Добро пожаловать!"]

                    lock_ids = get_apartment_lock_ids(apt_id)
                    generated_code = ""
                    if ttlock_client.is_configured and lock_ids:
                        try:
                            code_val, start_lbl, end_lbl = generate_guest_passcode_for_locks(
                                lock_ids=lock_ids,
                                phone=info.get("phone", ""),
                                full_name=info.get("full_name", ""),
                                checkin_str=info.get("checkin_date", ""),
                                checkout_str=info.get("checkout_date", ""),
                                apt_id=apt_id,
                            )
                            generated_code = str(code_val).strip()
                            msg_lines.append(
                                f"\n🔑 Ваш код от входной двери: {code_val}#\n"
                                f"(Обязательно нажмите символ # после цифр.)\n"
                                f"Действует с {start_lbl} до {end_lbl}."
                            )
                            if ADMIN_USER_ID.isdigit():
                                bot.send_message(
                                    user_id=int(ADMIN_USER_ID),
                                    text=(
                                        f"✅ Договор одобрен, код TTLock создан: {code_val}#\n"
                                        f"Гость: {info.get('full_name', '')} | Период: {start_lbl} — {end_lbl}"
                                    ),
                                )
                        except Exception as exc:
                            logger.error("Ошибка создания кода TTLock для guest_id=%s: %s", guest_id, exc)
                            if ADMIN_USER_ID.isdigit():
                                bot.send_message(
                                    user_id=int(ADMIN_USER_ID),
                                    text=f"⚠️ Договор одобрен, но код TTLock НЕ создался: {exc}\nСоздайте код вручную в приложении TTLock.",
                                )

                    APPROVED_GUESTS[guest_id] = info
                    # Сохраняем бронь в /app/data/bookings.json для автонапоминаний и кнопки «Я выехал»
                    bookings = load_bookings()
                    has_auto_welcome = bool(generated_code and lock_ids)
                    bookings[str(guest_id)] = {
                        **info,
                        "checked_out": False,
                        "reminded_morning": False,
                        "reminded_late": False,
                        "ttlock_passcode": generated_code,
                        "ttlock_lock_ids": lock_ids,
                        "approved_ts": time.time(),
                        "welcome_sent": not has_auto_welcome,
                        "approved_at": datetime.now(UFA_TZ).strftime("%d.%m.%Y %H:%M"),
                    }
                    save_bookings(bookings)

                    instruction = CHECKIN_INSTRUCTIONS.get(apt_id, "")
                    if instruction:
                        msg_lines.append("\n" + instruction)

                    buttons = []
                    if apt_id != "3":  # В Grand&Grand (б-р Ибрагимова, 90/2) заезд по инструкции, магниты в квартире
                        buttons.append([{"type": "callback", "text": "🔑 Запросить ссылку на домофон/шлагбаум", "payload": f"req_intercom:{apt_id}"}])
                    if has_auto_welcome:
                        msg_lines.append(
                            "\n✨ Как только вы откроете входную дверь своим кодом, я сразу пришлю "
                            "приветствие и все полезные кнопки (Wi-Fi, парковка, техника, продукты, афиша и т. д.)."
                        )
                        buttons.append([{"type": "callback", "text": "✅ Я уже в квартире", "payload": f"guest:entered:{apt_id}"}])
                    else:
                        msg_lines.append(
                            "\n🔐 Когда освободите квартиру, пожалуйста, нажмите кнопку «✅ Я выехал» ниже — "
                            "это сразу запустит проверку номера и ускорит возврат вашего залога!"
                        )
                        buttons.extend(build_guest_faq_rows(apt_id))
                        buttons.append([{"type": "callback", "text": "✅ Я выехал", "payload": f"guest:checkout:{apt_id}"}])
                        buttons.append([{"type": "callback", "text": "💬 Задать вопрос администратору", "payload": f"guest:ask_admin:{apt_id}"}])
                    bot.send_message(
                        user_id=guest_id,
                        text="\n".join(msg_lines),
                        buttons=buttons,
                    )

                    # Отправляем сохранённые видеоинструкции для этой квартиры
                    saved_videos = load_apartment_videos().get(apt_id, [])
                    for idx, v in enumerate(saved_videos, start=1):
                        try:
                            bot.send_message(
                                user_id=guest_id,
                                text=v.get("caption") or f"Видеоинструкция {idx}",
                                file_token=v["token"],
                                media_type=v.get("type", "video"),
                            )
                        except Exception as exc:
                            logger.warning("Не удалось отправить видео %s гостю %s: %s", idx, guest_id, exc)
                else:
                    bot.send_message(
                        user_id=guest_id,
                        text="Администратор проверил и подтвердил ваш договор! Добро пожаловать!",
                    )
            return
        elif payload == "video:done":
            if user_id in ADMIN_VIDEO_UPLOAD:
                apt_id = ADMIN_VIDEO_UPLOAD.pop(user_id)
                count = len(load_apartment_videos().get(apt_id, []))
                bot.send_message(
                    user_id=user_id,
                    text=f"✅ Готово! Для «{APARTMENTS.get(apt_id, {}).get('title', apt_id)}» сохранено видео: {count} шт.",
                )
            return
        elif payload.startswith("guest:entered:"):
            bookings = load_bookings()
            rec = bookings.get(str(user_id)) or APPROVED_GUESTS.get(user_id) or {}
            apt_id = payload.split(":", 2)[2] if payload.count(":") >= 2 else ""
            apt_id = apt_id or rec.get("apt_id", "")
            send_guest_welcome_menu(bot, user_id, apt_id, rec)
            if str(user_id) in bookings and not bookings[str(user_id)].get("welcome_sent"):
                bookings[str(user_id)]["welcome_sent"] = True
                bookings[str(user_id)]["welcome_sent_at"] = datetime.now(UFA_TZ).strftime("%d.%m.%Y %H:%M")
                save_bookings(bookings)
            return
        elif payload.startswith("guest:checkout:"):
            apt_id = payload.split(":", 2)[2]
            apt_info = APARTMENTS.get(apt_id, {})
            bookings = load_bookings()
            rec = bookings.get(str(user_id)) or APPROVED_GUESTS.get(user_id) or {}
            if rec.get("checked_out"):
                bot.send_message(user_id=user_id, text="Вы уже отметили выезд — проверка квартиры и возврат залога уже запущены! Спасибо!")
                return
            now_str = datetime.now(UFA_TZ).strftime("%H:%M")
            if str(user_id) in bookings:
                bookings[str(user_id)]["checked_out"] = True
                bookings[str(user_id)]["checked_out_at"] = datetime.now(UFA_TZ).strftime("%d.%m.%Y %H:%M")
                bookings[str(user_id)]["review_due_ts"] = time.time() + 3600
                bookings[str(user_id)]["review_sent"] = False
                save_bookings(bookings)
            greeting = extract_greeting_name(rec.get("full_name", ""))
            bot.send_message(
                user_id=user_id,
                text=(
                    f"Спасибо, {greeting}! Мы передали горничной, что квартира свободна — "
                    "проверка номера и возврат вашего залога уже запущены. "
                    "Будем рады видеть вас снова в iГости! 🙏"
                ),
            )
            notify_text = (
                f"🧹 Квартира свободна!\n"
                f"• Квартира: {apt_info.get('title', apt_id)} ({apt_info.get('address', '')})\n"
                f"• Гость: {rec.get('full_name', f'user_id={user_id}')}\n"
                f"• Время выезда: {now_str}\n"
                f"Можно начинать уборку и подготовку к следующим гостям."
            )
            if CLEANER_USER_ID.isdigit():
                try:
                    bot.send_message(user_id=int(CLEANER_USER_ID), text=notify_text)
                except Exception as exc:
                    logger.warning("Не удалось уведомить горничную %s: %s", CLEANER_USER_ID, exc)
            if ADMIN_USER_ID.isdigit():
                try:
                    bot.send_message(
                        user_id=int(ADMIN_USER_ID),
                        text=notify_text + f"\n• Телефон: {rec.get('phone', '—')}",
                    )
                except Exception as exc:
                    logger.warning("Не удалось уведомить админа о выезде: %s", exc)
            return
        elif payload.startswith("review:rate:"):
            parts = payload.split(":")
            if len(parts) < 4 or not parts[3].isdigit():
                return
            apt_id = parts[2]
            score = int(parts[3])
            apt_info = APARTMENTS.get(apt_id, {})
            apt_title = apt_info.get("title", apt_id)
            bookings = load_bookings()
            rec = bookings.get(str(user_id)) or APPROVED_GUESTS.get(user_id) or {}
            if str(user_id) in bookings:
                bookings[str(user_id)]["review_score"] = score
                save_bookings(bookings)
            if score >= 5:
                GUEST_FEEDBACK_PENDING.pop(user_id, None)
                src_name = rec.get("booking_source", "")
                src_hint = f"в сервисе «{src_name}»" if src_name and src_name not in {"Напрямую", "Другой сервис"} else "в сервисе по бронированию"
                guest_greeting = extract_greeting_name(rec.get("full_name", ""))
                if not guest_greeting or guest_greeting == "гость":
                    guest_greeting = (user.get("first_name") or "").strip() or "Дорогой гость"
                if str(user_id) in bookings:
                    bookings[str(user_id)]["coupon_issued"] = True
                    save_bookings(bookings)

                coupon_path = OUTPUT_DIR / f"coupon_{user_id}_{int(time.time())}.png"
                generated_coupon = None
                try:
                    generated_coupon = generate_discount_coupon_png(guest_greeting, coupon_path)
                except Exception as exc:
                    logger.warning("Ошибка генерации купона: %s", exc)

                coupon_caption = (
                    f"{guest_greeting}, Вы лучший гость! 🙏\n"
                    "Спасибо за высокую оценку 5/5 — дарим вам именной купон на скидку 10% на следующую прямую бронь!"
                )
                if generated_coupon and generated_coupon.exists():
                    try:
                        ctoken = bot.upload_image(generated_coupon)
                        for delay in (0.0, 1.5, 3.0):
                            if delay:
                                time.sleep(delay)
                            try:
                                bot.send_message(
                                    user_id=user_id,
                                    text=coupon_caption,
                                    file_token=ctoken,
                                    media_type="image",
                                )
                                break
                            except requests.HTTPError as exc:
                                err_text = exc.response.text if exc.response is not None else str(exc)
                                if "attachment.not.ready" in err_text:
                                    continue
                                raise
                    except Exception as exc:
                        logger.warning("Не удалось отправить купон-картинку гостю %s: %s", user_id, exc)
                        bot.send_message(user_id=user_id, text=coupon_caption)
                else:
                    bot.send_message(user_id=user_id, text=coupon_caption)

                bot.send_message(
                    user_id=user_id,
                    text=(
                        "Отличного Вам дня! Если вам понравилось проживание и вы хотите поделиться впечатлениями об этом, "
                        f"просьба оставить положительный отзыв {src_hint} либо в Яндексе:\n"
                        f"{YANDEX_REVIEWS_URL} 😉👍\n\n"
                        "Заранее благодарю! 🙏\n"
                        "Скидка 10% действует как для постоянного гостя (на 2-й и следующие визиты) — просто покажите купон или укажите в заявке, что вы уже жили у нас.\n\n"
                        "🌐 ЗАБРОНИРОВАТЬ НАПРЯМУЮ (без комиссий):\n"
                        "👉 https://app.igosti.ru/\n"
                        "📞 Или по телефону: 89273379436 (Владимир)\n\n"
                        "До новых встреч! 🤝"
                    ),
                    buttons=[[{"type": "link", "text": "🏠 Повторная бронь (−10%)", "url": "https://app.igosti.ru/"}]],
                )
                if ADMIN_USER_ID.isdigit():
                    try:
                        bot.send_message(
                            user_id=int(ADMIN_USER_ID),
                            text=(
                                f"🌟 Гость поставил оценку 5/5!\n"
                                f"• Квартира: {apt_title}\n"
                                f"• Гость: {rec.get('full_name', f'user_id={user_id}')}\n"
                                f"• Телефон: {rec.get('phone', '—')}\n"
                                f"• Сервис: {src_name or '—'}\n"
                                "• Выдан именной купон 10%\n"
                                "Отправлен именной купон, просьба об отзыве (сервис / Яндекс Карты) и контакты для прямой брони."
                            ),
                        )
                    except Exception as exc:
                        logger.warning("Не удалось уведомить админа об оценке 5: %s", exc)
            else:
                GUEST_FEEDBACK_PENDING[user_id] = {
                    "apt_id": apt_id,
                    "score": score,
                    "full_name": rec.get("full_name", f"user_id={user_id}"),
                    "phone": rec.get("phone", "—"),
                    "booking_source": rec.get("booking_source", "—"),
                    "dates": f"{rec.get('checkin_date', '—')} — {rec.get('checkout_date', '—')}",
                }
                bot.send_message(
                    user_id=user_id,
                    text=(
                        f"Спасибо за честную оценку ({score}/5) — для нас важно это знать. 🙏\n\n"
                        f"Подскажите, пожалуйста, что мы можем улучшить в «{apt_title}» для повышения уровня сервиса? "
                        "Ваше сообщение прочитает лично руководитель Владимир, и мы постараемся всё исправить."
                    ),
                    buttons=[[{"type": "callback", "text": "Пропустить", "payload": "review:skip"}]],
                )
            return
        elif payload == "review:skip":
            fb = GUEST_FEEDBACK_PENDING.pop(user_id, None)
            bot.send_message(user_id=user_id, text="Понял, спасибо за оценку! Будем рады видеть вас снова в iГости. 🙏")
            if fb and ADMIN_USER_ID.isdigit():
                try:
                    apt_title = APARTMENTS.get(fb["apt_id"], {}).get("title", fb["apt_id"])
                    bot.send_message(
                        user_id=int(ADMIN_USER_ID),
                        text=(
                            f"📝 Гость поставил оценку {fb['score']}/5 (без комментария)\n"
                            f"• Квартира: {apt_title}\n"
                            f"• Гость: {fb['full_name']}\n"
                            f"• Телефон: {fb['phone']}\n"
                            f"• Сервис: {fb['booking_source']}\n"
                            f"• Даты: {fb['dates']}"
                        ),
                    )
                except Exception as exc:
                    logger.warning("Не удалось уведомить админа о пропущенном отзыве: %s", exc)
            return
        elif payload.startswith("admin:remind_checkout:"):
            if not (ADMIN_USER_ID.isdigit() and str(user_id) == ADMIN_USER_ID):
                return
            parts = payload.split(":")
            if len(parts) < 4 or not parts[2].isdigit():
                return
            target_guest_id = int(parts[2])
            target_apt_id = parts[3]
            bookings = load_bookings()
            rec = bookings.get(str(target_guest_id)) or APPROVED_GUESTS.get(target_guest_id) or {}
            apt_title = APARTMENTS.get(target_apt_id, {}).get("title", target_apt_id or "квартиры")
            guest_name = rec.get("full_name", f"user_id={target_guest_id}")
            if rec.get("checked_out"):
                bot.send_message(
                    user_id=user_id,
                    text=f"ℹ️ Выезд гостя {guest_name} ({apt_title}) уже отмечен — повторное уведомление не отправлено.",
                )
                return
            greeting = extract_greeting_name(rec.get("full_name", ""))
            try:
                bot.send_message(
                    user_id=target_guest_id,
                    text=(
                        f"{greeting}, напоминаем о выезде из «{apt_title}».\n"
                        "Если вы уже освободили квартиру, пожалуйста, нажмите кнопку «✅ Я выехал» ниже — "
                        "это сразу запустит проверку номера и возврат вашего залога!"
                    ),
                    buttons=[
                        [{"type": "callback", "text": "✅ Я выехал", "payload": f"guest:checkout:{target_apt_id}"}],
                        [{"type": "callback", "text": "⏰ Задерживаюсь / продлить", "payload": f"guest:late_checkout:{target_apt_id}"}],
                    ],
                )
                bot.send_message(
                    user_id=user_id,
                    text=f"✅ Уведомление о выезде повторно отправлено гостю {guest_name} ({apt_title}).",
                )
            except Exception as exc:
                bot.send_message(
                    user_id=user_id,
                    text=f"⚠️ Не удалось отправить уведомление гостю {guest_name}: {exc}",
                )
            return
        elif payload.startswith("admin:early_checkout:"):
            if not (ADMIN_USER_ID.isdigit() and str(user_id) == ADMIN_USER_ID):
                return
            parts = payload.split(":")
            if len(parts) < 4 or not parts[2].isdigit():
                return
            target_guest_id = int(parts[2])
            target_apt_id = parts[3]
            bookings = load_bookings()
            key = str(target_guest_id)
            rec = bookings.get(key) or APPROVED_GUESTS.get(target_guest_id) or {}
            apt_title = APARTMENTS.get(target_apt_id, {}).get("title", target_apt_id or "квартиры")
            guest_name = rec.get("full_name", f"user_id={target_guest_id}")
            if rec.get("checked_out"):
                bot.send_message(
                    user_id=user_id,
                    text=f"ℹ️ Выезд гостя {guest_name} ({apt_title}) уже был отмечен ранее.",
                )
                return
            if key in bookings:
                bookings[key]["checked_out"] = True
                bookings[key]["checked_out_at"] = datetime.now(UFA_TZ).strftime("%d.%m.%Y %H:%M")
                bookings[key]["checked_out_by"] = "admin_early"
                if not bookings[key].get("review_sent"):
                    bookings[key]["review_due_ts"] = time.time() + 3600
                    bookings[key]["review_sent"] = False
                save_bookings(bookings)
            if target_guest_id in APPROVED_GUESTS:
                APPROVED_GUESTS[target_guest_id]["checked_out"] = True
            bot.send_message(
                user_id=user_id,
                text=(
                    f"✅ Отмечено: гость выехал раньше ({guest_name}, «{apt_title}»).\n"
                    "Напоминания о выезде остановлены, через 1 час бот отправит гостю запрос на оценку проживания."
                ),
            )
            return
        elif payload.startswith("guest:late_checkout:"):
            apt_id = payload.split(":", 2)[2]
            apt_info = APARTMENTS.get(apt_id, {})
            bookings = load_bookings()
            rec = bookings.get(str(user_id)) or APPROVED_GUESTS.get(user_id) or {}
            bot.send_message(
                user_id=user_id,
                text="Передали ваш запрос администратору! Владимир скоро свяжется с вами по времени выезда или продлению.",
            )
            if ADMIN_USER_ID.isdigit():
                bot.send_message(
                    user_id=int(ADMIN_USER_ID),
                    text=(
                        f"⏰ Запрос на поздний выезд / продление!\n"
                        f"• Квартира: {apt_info.get('title', apt_id)} ({apt_info.get('address', '')})\n"
                        f"• Гость: {rec.get('full_name', f'user_id={user_id}')}\n"
                        f"• Телефон: {rec.get('phone', '—')}\n"
                        f"• Дата выезда: {rec.get('checkout_date', '—')}"
                    ),
                )
            return
        elif payload.startswith("upsell_menu:"):
            apt_id = payload.split(":", 1)[1] if ":" in payload else ""
            if not apt_id or apt_id == "0":
                info = APPROVED_GUESTS.get(user_id) or load_bookings().get(str(user_id)) or {}
                apt_id = info.get("apt_id", "")
            rows = build_upsell_rows(apt_id)
            rows.append([{"type": "callback", "text": "💬 Задать вопрос администратору", "payload": f"guest:ask_admin:{apt_id or '0'}"}])
            bot.send_message(
                user_id=user_id,
                text=(
                    "➕ Дополнительные услуги (по запросу):\n"
                    "Выберите, что вам нужно — администратор уточнит наличие и стоимость, "
                    "а оплатить можно удобно по СБП."
                ),
                buttons=rows,
            )
            return
        elif payload.startswith("upsell:"):
            parts = payload.split(":", 2)
            key = parts[1] if len(parts) > 1 else ""
            apt_id = parts[2] if len(parts) > 2 else ""
            service_label = UPSELL_SERVICES.get(key)
            if service_label:
                info = APPROVED_GUESTS.get(user_id) or PENDING_APPROVALS.get(user_id) or load_bookings().get(str(user_id)) or {}
                apt_id = (apt_id if apt_id and apt_id != "0" else "") or info.get("apt_id", "")
                apt_title = APARTMENTS.get(apt_id, {}).get("title", "—")
                guest_name = info.get("full_name", f"user_id={user_id}")
                phone = info.get("phone", "—")
                dates = f"{info.get('checkin_date', '—')} — {info.get('checkout_date', '—')}"
                bot.send_message(
                    user_id=user_id,
                    text=(
                        f"✅ Запрос на «{service_label}» отправлен администратору!\n"
                        "Владимир скоро ответит вам здесь и уточнит стоимость и доступность."
                    ),
                )
                if ADMIN_USER_ID.isdigit():
                    bot.send_message(
                        user_id=int(ADMIN_USER_ID),
                        text=(
                            f"➕ Запрос на доп. услугу!\n"
                            f"• Услуга: {service_label}\n"
                            f"• Квартира: {apt_title}\n"
                            f"• Гость: {guest_name}\n"
                            f"• Телефон: {phone}\n"
                            f"• Даты: {dates}"
                        ),
                        buttons=[[{"type": "callback", "text": "↩️ Ответить гостю", "payload": f"admin:reply_guest:{user_id}:{apt_id or '0'}"}]],
                    )
            return
        elif payload.startswith("sights:view:"):
            info = APPROVED_GUESTS.get(user_id) or load_bookings().get(str(user_id)) or {}
            apt_id = payload.split(":", 2)[2] if payload.count(":") >= 2 else ""
            apt_id = (apt_id if apt_id and apt_id != "0" else "") or info.get("apt_id", "")
            nav_rows = build_guest_faq_rows(apt_id)
            nav_rows.append([{"type": "callback", "text": "💬 Задать вопрос администратору", "payload": f"guest:ask_admin:{apt_id or '0'}"}])
            sights = load_sights()
            if sights:
                for idx, item in enumerate(sights, start=1):
                    try:
                        token = item.get("token") or item.get("file_id") or ""
                        if token:
                            bot.send_message(
                                user_id=user_id,
                                text=(item.get("caption") or f"Достопримечательность Уфы #{idx}")[:1000],
                                file_token=token,
                                media_type="image",
                            )
                    except Exception as exc:
                        logger.warning("Не удалось отправить фото достопримечательности #%s: %s", idx, exc)
                bot.send_message(user_id=user_id, text="Куда хотите заглянуть ещё? Выберите раздел ниже:", buttons=nav_rows)
            else:
                bot.send_message(user_id=user_id, text=DEFAULT_UFA_SIGHTS, buttons=nav_rows)
            return
        elif payload.startswith("nearby:view:"):
            info = APPROVED_GUESTS.get(user_id) or load_bookings().get(str(user_id)) or {}
            apt_id = payload.split(":", 2)[2] if payload.count(":") >= 2 else ""
            apt_id = (apt_id if apt_id and apt_id != "0" else "") or info.get("apt_id", "")
            nav_rows = build_guest_faq_rows(apt_id)
            nav_rows.append([{"type": "callback", "text": "💬 Задать вопрос администратору", "payload": f"guest:ask_admin:{apt_id or '0'}"}])
            bot.send_message(user_id=user_id, text=build_nearby_text(apt_id), buttons=nav_rows)
            return
        elif payload.startswith("groceries:view:"):
            info = APPROVED_GUESTS.get(user_id) or load_bookings().get(str(user_id)) or {}
            apt_id = payload.split(":", 2)[2] if payload.count(":") >= 2 else ""
            apt_id = (apt_id if apt_id and apt_id != "0" else "") or info.get("apt_id", "")
            nav_rows = build_guest_faq_rows(apt_id)
            nav_rows.append([{"type": "callback", "text": "💬 Задать вопрос администратору", "payload": f"guest:ask_admin:{apt_id or '0'}"}])
            bot.send_message(user_id=user_id, text=build_groceries_text(apt_id), buttons=nav_rows)
            return
        elif payload.startswith("afisha:view:"):
            info = APPROVED_GUESTS.get(user_id) or load_bookings().get(str(user_id)) or {}
            apt_id = payload.split(":", 2)[2] if payload.count(":") >= 2 else ""
            apt_id = (apt_id if apt_id and apt_id != "0" else "") or info.get("apt_id", "")
            nav_rows = [[{"type": "link", "text": "🎟 Открыть Яндекс Афишу Уфы", "url": "https://afisha.yandex.ru/ufa"}]]
            nav_rows.extend(build_guest_faq_rows(apt_id))
            nav_rows.append([{"type": "callback", "text": "💬 Задать вопрос администратору", "payload": f"guest:ask_admin:{apt_id or '0'}"}])
            bot.send_message(user_id=user_id, text=load_afisha_text(), buttons=nav_rows)
            return
        elif payload.startswith("faq:"):
            parts = payload.split(":")
            topic = parts[1] if len(parts) > 1 else ""
            apt_id = parts[2] if len(parts) > 2 else ""
            if not apt_id or apt_id == "0":
                info = APPROVED_GUESTS.get(user_id) or load_bookings().get(str(user_id)) or {}
                apt_id = info.get("apt_id", "")
            faq_text = build_faq_text(topic, apt_id)
            if faq_text:
                nav_rows = build_guest_faq_rows(apt_id)
                nav_rows.append([{"type": "callback", "text": "💬 Задать вопрос администратору", "payload": f"guest:ask_admin:{apt_id or '0'}"}])
                if topic == "trash":
                    grp = TRASH_GROUP_BY_APT.get(apt_id, "")
                    trash_tok = load_trash_videos().get(grp, "")
                    if trash_tok:
                        try:
                            bot.send_message(
                                user_id=user_id,
                                text="Видеоинструкция: расположение мусорных контейнеров",
                                file_token=trash_tok,
                                media_type="video",
                            )
                        except Exception as exc:
                            logger.warning("Не удалось отправить видео мусорных контейнеров: %s", exc)
                bot.send_message(user_id=user_id, text=faq_text, buttons=nav_rows)
            return
        elif payload.startswith("guest:ask_admin:"):
            apt_id = payload.split(":", 2)[2]
            guest_info = APPROVED_GUESTS.get(user_id) or load_bookings().get(str(user_id)) or {}
            GUEST_SUPPORT_PENDING[user_id] = {
                "apt_id": apt_id,
                "full_name": guest_info.get("full_name", f"user_id={user_id}"),
                "phone": guest_info.get("phone", "—"),
                "dates": f"{guest_info.get('checkin_date', '—')} — {guest_info.get('checkout_date', '—')}",
            }
            bot.send_message(
                user_id=user_id,
                text=(
                    "Напишите ваш вопрос одним сообщением (текст, фото или файл) — "
                    "мы сразу передадим его администратору Владимиру.\n\n"
                    f"📞 На экстренный случай / для звонка: {LANDLORD['phone']} (Владимир)"
                ),
                buttons=[[{"type": "callback", "text": "❌ Отмена", "payload": "guest:cancel_ask"}]],
            )
            return
        elif payload == "guest:cancel_ask":
            GUEST_SUPPORT_PENDING.pop(user_id, None)
            bot.send_message(user_id=user_id, text="Обращение отменено. Если появятся вопросы — мы на связи!")
            return
        elif payload.startswith("admin:reply_guest:"):
            if not (ADMIN_USER_ID.isdigit() and str(user_id) == ADMIN_USER_ID):
                return
            parts = payload.split(":")
            if len(parts) < 4 or not parts[2].isdigit():
                return
            target_guest_id = int(parts[2])
            target_apt_id = parts[3]
            apt_title = APARTMENTS.get(target_apt_id, {}).get("title", target_apt_id)
            guest_info = APPROVED_GUESTS.get(target_guest_id) or load_bookings().get(str(target_guest_id)) or {}
            guest_name = guest_info.get("full_name", f"user_id={target_guest_id}")
            ADMIN_GUEST_REPLY[user_id] = {
                "guest_id": target_guest_id,
                "apt_id": target_apt_id,
                "guest_name": guest_name,
            }
            bot.send_message(
                user_id=user_id,
                text=(
                    f"Напишите ответ для гостя:\n"
                    f"• {guest_name}\n"
                    f"• Квартира: {apt_title}\n\n"
                    "Следующее ваше сообщение (текст, фото или файл) бот перешлёт гостю прямо в чат."
                ),
                buttons=[[{"type": "callback", "text": "❌ Отмена", "payload": "admin:cancel_reply"}]],
            )
            return
        elif payload == "admin:cancel_reply":
            ADMIN_GUEST_REPLY.pop(user_id, None)
            bot.send_message(user_id=user_id, text="Ответ гостю отменён.")
            return
        elif payload.startswith("req_intercom:"):
            apt_id = payload.split(":", 1)[1]
            apt_info = APARTMENTS.get(apt_id, {})
            guest_info = APPROVED_GUESTS.get(user_id) or load_bookings().get(str(user_id)) or {}
            bot.send_message(
                user_id=user_id,
                text="Запрос отправлен! Администратор в ближайшее время пришлёт вам свежую ссылку на домофон/шлагбаум.",
            )
            if ADMIN_USER_ID.isdigit():
                bot.send_message(
                    user_id=int(ADMIN_USER_ID),
                    text=(
                        f"🔑 Запрос на 24-часовую ссылку домофона/шлагбаума!\n"
                        f"• Квартира: {apt_info.get('title', apt_id)} ({apt_info.get('address', '')})\n"
                        f"• Гость: {guest_info.get('full_name', f'user_id={user_id}')}\n"
                        f"• Телефон: {guest_info.get('phone', '—')}\n"
                        f"• Даты: {guest_info.get('checkin_date', '—')} — {guest_info.get('checkout_date', '—')}"
                    ),
                    buttons=[
                        [{"type": "callback", "text": "📤 Отправить ссылку гостю", "payload": f"admin:send_link:{user_id}:{apt_id}"}],
                    ],
                )
            return
        elif payload.startswith("admin:send_link:"):
            if not (ADMIN_USER_ID.isdigit() and str(user_id) == ADMIN_USER_ID):
                return
            parts = payload.split(":")
            if len(parts) < 4 or not parts[2].isdigit():
                return
            target_guest_id = int(parts[2])
            target_apt_id = parts[3]
            apt_title = APARTMENTS.get(target_apt_id, {}).get("title", target_apt_id)
            guest_info = APPROVED_GUESTS.get(target_guest_id) or load_bookings().get(str(target_guest_id)) or {}
            guest_name = guest_info.get("full_name", f"user_id={target_guest_id}")
            ADMIN_LINK_REPLY[user_id] = {
                "guest_id": target_guest_id,
                "apt_id": target_apt_id,
                "guest_name": guest_name,
            }
            bot.send_message(
                user_id=user_id,
                text=(
                    f"Вставьте и отправьте сюда ссылку на домофон/шлагбаум для гостя:\n"
                    f"• {guest_name}\n"
                    f"• Квартира: {apt_title}\n\n"
                    "Следующее ваше сообщение бот автоматически перешлёт гостю в его чат."
                ),
                buttons=[[{"type": "callback", "text": "❌ Отмена", "payload": "admin:cancel_link"}]],
            )
            return
        elif payload.startswith("admin:req_pay:"):
            if not (ADMIN_USER_ID.isdigit() and str(user_id) == ADMIN_USER_ID):
                return
            guest_id_str = payload.split(":", 2)[2]
            if not guest_id_str.isdigit():
                return
            target_guest_id = int(guest_id_str)
            info = PENDING_APPROVALS.get(target_guest_id) or {}
            apt_id = info.get("apt_id", "")
            apt_title = APARTMENTS.get(apt_id, {}).get("title", apt_id or "квартиры")
            guest_name = info.get("full_name", f"user_id={target_guest_id}")
            ADMIN_PAY_REPLY[user_id] = {
                "guest_id": target_guest_id,
                "apt_id": apt_id,
                "guest_name": guest_name,
                "phone": info.get("phone", "—"),
            }
            bot.send_message(
                user_id=user_id,
                text=(
                    f"Введите сумму остатка за аренду для гостя:\n"
                    f"• {guest_name}\n"
                    f"• Квартира: {apt_title}\n\n"
                    "Например: 5400\n"
                    "Если нужно сразу прикрепить ссылку на возвратный залог из RealtyCalendar — "
                    "напишите её на второй строке или через пробел (например: 5400 https://...)." 
                ),
                buttons=[[{"type": "callback", "text": "❌ Отмена", "payload": "admin:cancel_pay"}]],
            )
            return
        elif payload == "admin:cancel_pay":
            ADMIN_PAY_REPLY.pop(user_id, None)
            bot.send_message(user_id=user_id, text="Запрос оплаты отменён.")
            return
        elif payload.startswith("guest:paid:"):
            pay_info = GUEST_AWAITING_PAYMENT.get(user_id) or PENDING_APPROVALS.get(user_id) or {}
            apt_id = payload.split(":", 2)[2] or pay_info.get("apt_id", "")
            apt_title = APARTMENTS.get(apt_id, {}).get("title", apt_id or "—")
            bot.send_message(
                user_id=user_id,
                text=(
                    "Спасибо! Мы уведомили администратора об оплате.\n"
                    "Если удобно, можете прислать сюда скриншот чека — это ускорит проверку. "
                    "Как только платёж подтвердится, бот сразу пришлёт код от двери и инструкцию!"
                ),
            )
            if ADMIN_USER_ID.isdigit():
                bot.send_message(
                    user_id=int(ADMIN_USER_ID),
                    text=(
                        f"💳 Гость нажал «Я оплатил»!\n"
                        f"• Квартира: {apt_title}\n"
                        f"• Гость: {pay_info.get('full_name', f'user_id={user_id}')}\n"
                        f"• Телефон: {pay_info.get('phone', '—')}\n"
                        f"• Запрошенная сумма: {pay_info.get('amount', '—')}"
                    ),
                    buttons=[
                        [
                            {"type": "callback", "text": "✅ Одобрить договор", "payload": f"admin:approve:{user_id}"},
                            {"type": "callback", "text": "❌ Отклонить", "payload": f"admin:reject:{user_id}"},
                        ]
                    ],
                )
            return
        elif payload.startswith("admin:docs_no:"):
            guest_id_str = payload.split(":", 2)[2]
            if guest_id_str.isdigit():
                bookings = load_bookings()
                rec = bookings.get(guest_id_str)
                if rec is not None:
                    rec["reporting_docs_enabled"] = False
                    save_bookings(bookings)
                if int(guest_id_str) in PENDING_APPROVALS:
                    PENDING_APPROVALS[int(guest_id_str)]["reporting_docs_enabled"] = False
                bot.send_message(user_id=user_id, text="👌 Ок, отчётные документы этому гостю не нужны — бот работает в обычном режиме.")
            return
        elif payload.startswith("admin:docs_yes:"):
            guest_id_str = payload.split(":", 2)[2]
            if guest_id_str.isdigit():
                gid = int(guest_id_str)
                info = PENDING_APPROVALS.get(gid) or APPROVED_GUESTS.get(gid) or load_bookings().get(guest_id_str) or {}
                if not info:
                    bot.send_message(user_id=user_id, text="Не удалось найти данные этого гостя в активной сессии.")
                    return
                ADMIN_DOCS_PRICE_PENDING[user_id] = {"guest_id": gid, "info": dict(info)}
                bot.send_message(
                    user_id=user_id,
                    text=(
                        f"📑 Отчётные документы для гостя: {info.get('full_name', f'id={gid}')}\n"
                        f"Период: {info.get('checkin_date', '—')} — {info.get('checkout_date', '—')}\n\n"
                        "Введите общую стоимость проживания в рублях (одним числом, например: 28500).\n"
                        "Бот сам посчитает сутки и стоимость 1 суток, а комплект (Договор, Акт, Справка) "
                        "автоматически отправится гостю в день выезда в 10:00.\n\n"
                        "Для отмены отправьте /cancel"
                    ),
                )
            return
        elif payload.startswith("admin:docs_send_now:"):
            guest_id_str = payload.split(":", 2)[2]
            if guest_id_str.isdigit():
                gid = int(guest_id_str)
                bookings = load_bookings()
                rec = bookings.get(guest_id_str) or PENDING_APPROVALS.get(gid) or APPROVED_GUESTS.get(gid) or {}
                if not rec or not rec.get("reporting_total_rub"):
                    bot.send_message(user_id=user_id, text="Сначала укажите стоимость проживания через кнопку «📑 Отчётные док-ты: ДА».")
                    return
                try:
                    bundle = send_reporting_docs_bundle(bot, gid, rec)
                    if guest_id_str in bookings:
                        bookings[guest_id_str]["reporting_sent"] = True
                        bookings[guest_id_str]["reporting_sent_at"] = datetime.now(UFA_TZ).strftime("%d.%m.%Y %H:%M")
                        save_bookings(bookings)
                    bot.send_message(
                        user_id=user_id,
                        text=(
                            f"✅ Комплект отчётных документов отправлен гостю ({rec.get('full_name', gid)}):\n"
                            f"• {bundle['nights']} сут. × {format_rub(bundle['per_night'])} ₽ = {format_rub(bundle['total_rub'], False)} ₽"
                        ),
                    )
                except Exception as exc:
                    bot.send_message(user_id=user_id, text=f"Ошибка отправки отчётных документов: {exc}")
            return
        elif payload.startswith("admin:docs_schedule:"):
            guest_id_str = payload.split(":", 2)[2]
            if guest_id_str.isdigit():
                gid = int(guest_id_str)
                bookings = load_bookings()
                rec = bookings.get(guest_id_str)
                if not rec or not rec.get("reporting_total_rub"):
                    bot.send_message(user_id=user_id, text="Сначала укажите стоимость проживания через кнопку «📑 Отчётные док-ты: ДА».")
                    return
                due_ts = rec.get("reporting_due_ts") or _calc_reporting_due_ts(rec.get("checkout_date", ""))
                rec["reporting_docs_enabled"] = True
                rec["reporting_due_ts"] = due_ts
                rec["reporting_sent"] = False
                bookings[guest_id_str] = rec
                save_bookings(bookings)
                if gid in PENDING_APPROVALS:
                    PENDING_APPROVALS[gid]["reporting_docs_enabled"] = True
                    PENDING_APPROVALS[gid]["reporting_due_ts"] = due_ts
                if gid in APPROVED_GUESTS:
                    APPROVED_GUESTS[gid]["reporting_docs_enabled"] = True
                    APPROVED_GUESTS[gid]["reporting_due_ts"] = due_ts
                due_str = datetime.fromtimestamp(due_ts, tz=UFA_TZ).strftime("%d.%m.%Y в %H:%M")
                bot.send_message(
                    user_id=user_id,
                    text=(
                        f"📅 Готово! Отчётные документы для {rec.get('full_name', f'id={gid}')} "
                        f"автоматически отправятся в день выезда: {due_str} (Уфа).\n"
                        f"• {rec.get('reporting_nights', 1)} сут. × {format_rub(rec.get('reporting_per_night', rec['reporting_total_rub']))} ₽ "
                        f"= {format_rub(rec['reporting_total_rub'], False)} ₽"
                    ),
                )
            return
        elif payload.startswith("admin:testdocs:"):
            apt_id_t = payload.split(":", 2)[2].strip()
            if apt_id_t not in APARTMENTS:
                bot.send_message(user_id=user_id, text="Неизвестная квартира.")
                return
            apt_title_t = APARTMENTS[apt_id_t]["title"]
            bot.send_message(user_id=user_id, text=f"Формирую тестовый комплект для «{apt_title_t}» (Договор, Акт, Справка)...")
            try:
                sample = _sample_reporting_data(apt_id_t)
                send_reporting_docs_bundle(
                    bot,
                    user_id,
                    sample,
                    header_text=(
                        f"🧪 Тестовый комплект для «{apt_title_t}»:\n"
                        f"• Адрес: {APARTMENTS[apt_id_t]['address']}\n"
                        f"• Период: {sample['checkin_date']} — {sample['checkout_date']} (5 сут.)\n"
                        f"• Сумма: 28 500 ₽ → бот сам посчитал 5 700,00 ₽/сут."
                    ),
                )
            except Exception as exc:
                logger.exception("Ошибка в admin:testdocs: %s", exc)
                bot.send_message(user_id=user_id, text=f"Не удалось сформировать тестовые документы: {exc}")
            return
        elif payload == "admin:open_testdocs":
            btns_td = [
                [{"type": "callback", "text": f"{aid_t}. {apt_t['title']}", "payload": f"admin:testdocs:{aid_t}"}]
                for aid_t, apt_t in APARTMENTS.items()
            ]
            bot.send_message(user_id=user_id, text="Выберите квартиру для тестовых отчётных документов:", buttons=btns_td)
            return
        elif payload == "admin:open_privet":
            btns_p = [
                [{"type": "callback", "text": f"{aid_p}. {apt_p['title']}", "payload": f"admin:privet:{aid_p}"}]
                for aid_p, apt_p in APARTMENTS.items()
            ]
            bot.send_message(user_id=user_id, text="Выберите квартиру, чтобы получить текст приветствия для гостя:", buttons=btns_p)
            return
        elif payload.startswith("admin:privet:"):
            aid_p = payload.split(":", 2)[2].strip()
            if aid_p in APARTMENTS:
                bot.send_message(user_id=user_id, text=build_guest_greeting_text(aid_p))
            return
        elif payload == "admin:open_excel":
            target_file = GUESTS_XLSX_PATH if GUESTS_XLSX_PATH.exists() else (GUESTS_CSV_PATH if GUESTS_CSV_PATH.exists() else None)
            if not target_file:
                bot.send_message(user_id=user_id, text="Таблица гостей пока пуста — она создастся после первого подписанного договора.")
            else:
                try:
                    bot.send_pdf_with_retry(user_id=user_id, text=f"📊 Актуальная таблица гостей ({target_file.name}).", file_path=target_file)
                except Exception as exc:
                    bot.send_message(user_id=user_id, text=f"Не удалось отправить таблицу: {exc}")
            return
        elif payload == "guest:direct_booking":
            session = USER_SESSIONS.get(user_id)
            if not session:
                bot.send_message(user_id=user_id, text="Сессия не найдена. Начните оформление командой /start.")
                return
            session["direct_booking"] = True
            session.pop("passport_photo_token", None)
            session.pop("passport_photo_type", None)
            if session.get("edit_mode"):
                session["edit_mode"] = False
                show_confirmation(bot, user_id, session)
            else:
                session["step"] = "checkin_date"
                bot.send_message(user_id=user_id, text="Отлично, отмечено: бронь напрямую.\n\nШаг 4 из 8. Укажите дату заезда (например: 15.12.2026):")
            return
        elif payload == "admin:cleanlocks_preview":
            bot.send_message(user_id=user_id, text="Проверяю замки TTLock на истёкшие временные коды (старше 24 ч)...")
            try:
                res = find_expired_ttlock_passcodes(max_age_hours=24)
                items = res["items"]
                if not items:
                    bot.send_message(user_id=user_id, text="✅ На всех замках нет истёкших временных кодов старше 24 часов — чистить нечего.")
                    return
                lines = [f"🧹 Найдено истёкших временных кодов (старше 24 ч): {len(items)} шт.\n"]
                for info in res["per_lock"]:
                    lines.append(f"• {info['lock_alias']}: {info['count']} шт.")
                    for s in info["samples"]:
                        lines.append(f"   — {s['name']} (до {s['end_str']})")
                lines.append("\nПостоянные коды (type=2), действующие и будущие НЕ будут затронуты.")
                bot.send_message(
                    user_id=user_id,
                    text="\n".join(lines)[:3800],
                    buttons=[
                        [{"type": "callback", "text": f"🗑 Удалить истёкшие ({len(items)} шт.)", "payload": "admin:cleanlocks_confirm"}],
                    ],
                )
            except Exception as exc:
                logger.exception("Ошибка при проверке кодов TTLock: %s", exc)
                bot.send_message(user_id=user_id, text=f"Не удалось проверить замки TTLock: {exc}")
            return
        elif payload == "admin:cleanlocks_confirm":
            bot.send_message(user_id=user_id, text="Удаляю истёкшие временные коды с замков TTLock...")
            try:
                res = find_expired_ttlock_passcodes(max_age_hours=24)
                items = res["items"]
                if not items:
                    bot.send_message(user_id=user_id, text="✅ Истёкших кодов уже нет.")
                    return
                deleted = 0
                failed = 0
                for it in items:
                    try:
                        ttlock_client.delete_keyboard_passcode(it["lock_id"], it["pwd_id"])
                        deleted += 1
                    except Exception as exc:
                        failed += 1
                        logger.warning("Не удалось удалить код %s на замке %s: %s", it["pwd_id"], it["lock_id"], exc)
                    time.sleep(0.25)
                bot.send_message(
                    user_id=user_id,
                    text=(
                        f"✅ Очистка завершена!\n"
                        f"• Удалено: {deleted} шт.\n"
                        f"• Ошибок: {failed} шт."
                    ),
                )
            except Exception as exc:
                logger.exception("Ошибка при удалении кодов TTLock: %s", exc)
                bot.send_message(user_id=user_id, text=f"Ошибка очистки замков TTLock: {exc}")
            return
        elif payload == "admin:delcode_menu":
            bot.send_message(user_id=user_id, text="Загружаю действующие и будущие временные коды TTLock...")
            try:
                items = find_active_or_future_ttlock_passcodes()
                if not items:
                    bot.send_message(user_id=user_id, text="Действующих или будущих временных кодов (type=3) не найдено.")
                    return
                btns = []
                for it in items[:25]:
                    short_alias = it["lock_alias"][:14]
                    short_name = it["name"][:18]
                    label = f"🔑 {short_name} · {short_alias} (до {it['end_str']})"
                    btns.append([{"type": "callback", "text": label[:60], "payload": f"admin:delcode_ask:{it['lock_id']}:{it['pwd_id']}"}])
                bot.send_message(
                    user_id=user_id,
                    text=(
                        f"Выберите код гостя, который нужно срочно удалить (показано {len(btns)} из {len(items)}):\n"
                        "Постоянные коды (type=2) здесь скрыты и защищены."
                    ),
                    buttons=btns,
                )
            except Exception as exc:
                logger.exception("Ошибка в admin:delcode_menu: %s", exc)
                bot.send_message(user_id=user_id, text=f"Не удалось загрузить коды TTLock: {exc}")
            return
        elif payload.startswith("admin:delcode_ask:"):
            parts_dc = payload.split(":")
            if len(parts_dc) == 4 and parts_dc[2].isdigit() and parts_dc[3].isdigit():
                lid, pid = int(parts_dc[2]), int(parts_dc[3])
                bot.send_message(
                    user_id=user_id,
                    text=f"⚠️ Точно удалить этот код с замка прямо сейчас?\nГость больше не сможет открыть дверь.",
                    buttons=[
                        [
                            {"type": "callback", "text": "🗑 Да, удалить код", "payload": f"admin:delcode_yes:{lid}:{pid}"},
                            {"type": "callback", "text": "Отмена", "payload": "admin:delcode_cancel"},
                        ]
                    ],
                )
            return
        elif payload == "admin:delcode_cancel":
            bot.send_message(user_id=user_id, text="👌 Удаление отменено, код продолжает работать.")
            return
        elif payload.startswith("admin:delcode_yes:"):
            parts_dc = payload.split(":")
            if len(parts_dc) == 4 and parts_dc[2].isdigit() and parts_dc[3].isdigit():
                lid, pid = int(parts_dc[2]), int(parts_dc[3])
                try:
                    ttlock_client.delete_keyboard_passcode(lid, pid)
                    bot.send_message(user_id=user_id, text="✅ Код успешно удалён с замка — доступ закрыт немедленно.")
                except Exception as exc:
                    bot.send_message(user_id=user_id, text=f"Не удалось удалить код: {exc}")
            return
        elif payload.startswith("guest:co_plan:"):
            parts_cp = payload.split(":")
            if len(parts_cp) >= 4:
                choice = parts_cp[2].strip()
                apt_id_cp = parts_cp[3].strip()
                co_t, half_t = _get_late_checkout_cutoff(apt_id_cp)
                apt_title_cp = APARTMENTS.get(apt_id_cp, {}).get("title", "квартиры")
                bookings = load_bookings()
                rec = bookings.get(str(user_id)) or APPROVED_GUESTS.get(user_id) or {}
                guest_name_cp = rec.get("full_name", f"user_id={user_id}")
                guest_phone_cp = rec.get("phone", "—")
                co_date_cp = rec.get("checkout_date", "завтра")

                labels = {
                    "ontime": (
                        f"Выезд по правилам до {co_t}",
                        f"Спасибо! Зафиксировали, что вы выедете по правилам до {co_t}. Хорошей дороги! 🙏",
                    ),
                    "half": (
                        f"Поздний выезд до {half_t} (оплата как за полсуток)",
                        f"Запрос на поздний выезд до {half_t} (оплата как за полсуток) передан администратору! Мы скоро подтвердим возможность.",
                    ),
                    "full": (
                        f"Поздний выезд после {half_t} (оплата как за сутки)",
                        f"Запрос на поздний выезд после {half_t} (оплата как за сутки) передан администратору! Мы скоро подтвердим возможность.",
                    ),
                    "extend": (
                        "Продление проживания на сутки и более",
                        "Запрос на продление проживания передан администратору! Мы скоро проверим свободные даты и напишем вам.",
                    ),
                }
                admin_label, guest_reply = labels.get(choice, ("Неизвестный выбор", "Принято!"))
                if str(user_id) in bookings:
                    bookings[str(user_id)]["checkout_plan"] = choice
                    bookings[str(user_id)]["checkout_plan_label"] = admin_label
                    bookings[str(user_id)]["checkout_plan_at"] = datetime.now(UFA_TZ).strftime("%d.%m.%Y %H:%M")
                    save_bookings(bookings)
                bot.send_message(user_id=user_id, text=guest_reply)
                if ADMIN_USER_ID.isdigit():
                    admin_msg = (
                        f"📋 План выезда гостя:\n"
                        f"• Квартира: {apt_title_cp}\n"
                        f"• Гость: {guest_name_cp}\n"
                        f"• Телефон: {guest_phone_cp}\n"
                        f"• Дата выезда: {co_date_cp}\n"
                        f"• Выбор: {admin_label}"
                    )
                    try:
                        bot.send_message(user_id=int(ADMIN_USER_ID), text=admin_msg)
                    except Exception as exc:
                        logger.warning("Не удалось отправить план выезда админу: %s", exc)
            return
        elif payload == "admin:open_testtrash":
            btns_tt = [
                [{"type": "callback", "text": f"{aid_t}. {apt_t['title']}", "payload": f"admin:testtrash:{aid_t}"}]
                for aid_t, apt_t in APARTMENTS.items()
            ]
            bot.send_message(user_id=user_id, text="Выберите квартиру для теста напоминания (видео мусорки + кнопки выезда/продления):", buttons=btns_tt)
            return
        elif payload.startswith("admin:testtrash:"):
            apt_id_t = payload.split(":", 2)[2].strip()
            if apt_id_t in APARTMENTS:
                try:
                    _send_test_eve_reminder(bot, user_id, apt_id_t)
                except Exception as exc:
                    bot.send_message(user_id=user_id, text=f"Ошибка тестовой отправки: {exc}")
            return
        elif payload == "admin:cancel_link":
            ADMIN_LINK_REPLY.pop(user_id, None)
            bot.send_message(user_id=user_id, text="Отправка ссылки отменена.")
            return
        elif payload.startswith("admin:reject:"):
            guest_id = payload.split(":", 2)[2]
            if guest_id.isdigit():
                PENDING_APPROVALS.pop(int(guest_id), None)
                bot.send_message(
                    user_id=int(guest_id),
                    text=(
                        "Администратор попросил уточнить данные в договоре. "
                        "Пожалуйста, свяжитесь с администратором или заполните договор заново командой /start."
                    ),
                )
            return
        elif payload == "confirm:yes":
            if session and session.get("step") == "confirm":
                finalize_contract(bot, user_id, session)
        elif payload == "confirm:restart":
            start_apartment_menu(bot, user_id)
        elif payload == "confirm:edit_menu":
            if session:
                show_edit_menu(bot, user_id)
        elif payload == "email:skip":
            if session:
                session["email"] = ""
                show_confirmation(bot, user_id, session)
            return
        elif payload == "edit:back":
            if session:
                show_confirmation(bot, user_id, session)
        elif payload.startswith("edit:") and session:
            field = payload.split(":", 1)[1]
            session["edit_mode"] = True
            if field == "apt":
                start_apartment_menu(bot, user_id, edit_mode=True)
            elif field == "full_name":
                session["step"] = "full_name"
                bot.send_message(user_id=user_id, text="Введите исправленные ФИО полностью:")
            elif field == "passport":
                session["step"] = "passport"
                bot.send_message(user_id=user_id, text="Введите исправленные серию и номер паспорта (например: 8012 345678):")
            elif field == "passport_photo":
                session["step"] = "passport_photo"
                bot.send_message(
                    user_id=user_id,
                    text="Пришлите скриншот ваучера бронирования с сервиса или нажмите «🤝 Бронь напрямую»:",
                    buttons=[[{"type": "callback", "text": "🤝 Бронь напрямую", "payload": "guest:direct_booking"}]],
                )
            elif field == "checkin_date":
                session["step"] = "checkin_date"
                bot.send_message(user_id=user_id, text="Введите исправленную дату заезда (например: 16.12.2026):")
            elif field == "checkout_date":
                session["step"] = "checkout_date"
                bot.send_message(user_id=user_id, text="Введите исправленную дату выезда (например: 18.12.2026):")
            elif field == "booking_source":
                session["step"] = "booking_source"
                show_booking_source_buttons(bot, user_id, is_edit=True)
            elif field == "price":
                session["step"] = "price"
                bot.send_message(user_id=user_id, text="Введите исправленную стоимость проживания в рублях:")
            elif field == "email":
                session["step"] = "email"
                bot.send_message(
                    user_id=user_id,
                    text="Введите исправленный e-mail (электронную почту, например: name@mail.ru):",
                    buttons=[[{"type": "callback", "text": "Оставить пустым", "payload": "email:skip"}]],
                )
        return

    # 3. Текстовое сообщение от гостя
    if upd_type == "message_created":
        msg = upd.get("message") or {}
        sender = msg.get("sender") or {}
        if sender.get("is_bot"):
            return
        user_id = sender.get("user_id")
        body = msg.get("body") or {}
        text = (body.get("text") or "").strip()
        attachments = body.get("attachments") or []
        if not user_id:
            return
        logger.info("Сообщение от user_id=%s (%s): %s", user_id, sender.get("first_name", ""), text)

        session = USER_SESSIONS.get(user_id)
        if session and session.get("step") == "awaiting_signature":
            contact_att = next((a for a in attachments if a.get("type") == "contact"), None)
            if contact_att:
                vcf = (contact_att.get("payload") or {}).get("vcf_info") or ""
                tel_match = re.search(r"TEL[^:]*:([^\r\n]+)", vcf)
                phone = tel_match.group(1).strip() if tel_match else "Подтверждён в MAX"
                complete_signature(bot, user_id, session, phone)
                return

        is_admin = ADMIN_USER_ID.isdigit() and str(user_id) == ADMIN_USER_ID
        if is_admin and user_id in ADMIN_AFISHA_EDIT and text:
            if text.strip().lower() in {"/cancel", "отмена"}:
                ADMIN_AFISHA_EDIT.pop(user_id, None)
                bot.send_message(user_id=user_id, text="Обновление афиши отменено.")
                return
            ADMIN_AFISHA_EDIT.pop(user_id, None)
            save_afisha_text(text)
            bot.send_message(user_id=user_id, text="✅ Афиша Уфы обновлена! Гости уже видят новую подборку по кнопке «🎭 Афиша Уфы».")
            return

        if is_admin and user_id in ADMIN_SIGHT_UPLOAD:
            if text.strip().lower() in {"/done", "/cancel", "готово", "отмена"}:
                ADMIN_SIGHT_UPLOAD.pop(user_id, None)
                bot.send_message(user_id=user_id, text=f"✅ Готово! Сохранено фото достопримечательностей: {len(load_sights())} шт.")
                return
            img_att = next((a for a in attachments if a.get("type") == "image"), None)
            if img_att:
                itoken = (img_att.get("payload") or {}).get("token")
                if itoken:
                    items = load_sights()
                    items.append({"token": itoken, "caption": text or f"Достопримечательность Уфы #{len(items) + 1}"})
                    save_sights(items)
                    bot.send_message(
                        user_id=user_id,
                        text=f"📸 Фото #{len(items)} сохранено! Пришлите следующее фото с подписью или отправьте /done.",
                    )
                    return

        if is_admin and user_id in ADMIN_TRASH_UPLOAD:
            if text.strip().lower() in {"/cancel", "отмена"}:
                ADMIN_TRASH_UPLOAD.pop(user_id, None)
                bot.send_message(user_id=user_id, text="Загрузка видео мусорки отменена.")
                return
            vid_att = next((a for a in attachments if a.get("type") in {"video", "file"}), None)
            if vid_att:
                vtoken = (vid_att.get("payload") or {}).get("token")
                if vtoken:
                    grp = ADMIN_TRASH_UPLOAD.pop(user_id)
                    tv = load_trash_videos()
                    tv[grp] = vtoken
                    save_trash_videos(tv)
                    bot.send_message(
                        user_id=user_id,
                        text=f"✅ Видео мусорных контейнеров сохранено для «{TRASH_GROUP_LABELS.get(grp, grp)}»!",
                    )
                    return

        if is_admin and user_id in ADMIN_VIDEO_UPLOAD:
            if text.strip().lower() in {"/done", "готово"}:
                apt_id = ADMIN_VIDEO_UPLOAD.pop(user_id)
                count = len(load_apartment_videos().get(apt_id, []))
                bot.send_message(
                    user_id=user_id,
                    text=f"✅ Готово! Для «{APARTMENTS.get(apt_id, {}).get('title', apt_id)}» сохранено видео: {count} шт.",
                )
                return
            vid_att = next((a for a in attachments if a.get("type") in {"video", "file"}), None)
            if vid_att:
                vtoken = (vid_att.get("payload") or {}).get("token")
                vtype = vid_att.get("type", "video")
                if vtoken:
                    apt_id = ADMIN_VIDEO_UPLOAD[user_id]
                    all_v = load_apartment_videos()
                    lst = all_v.setdefault(apt_id, [])
                    lst.append({"token": vtoken, "type": vtype, "caption": text or f"Видеоинструкция {len(lst) + 1}"})
                    save_apartment_videos(all_v)
                    bot.send_message(
                        user_id=user_id,
                        text=(
                            f"📹 Видео #{len(lst)} сохранено для «{APARTMENTS[apt_id]['title']}»!\n"
                            "Пришлите следующее видео или нажмите «Готово»."
                        ),
                        buttons=[[{"type": "callback", "text": "✅ Готово", "payload": "video:done"}]],
                    )
                    return

        if is_admin and user_id in ADMIN_PAY_REPLY and text:
            if text.strip().lower() in {"/cancel", "отмена"}:
                ADMIN_PAY_REPLY.pop(user_id, None)
                bot.send_message(user_id=user_id, text="Запрос оплаты отменён.")
                return
            target = ADMIN_PAY_REPLY.pop(user_id)
            url_match = re.search(r"https?://\S+", text)
            deposit_url = url_match.group(0) if url_match else ""
            amount_raw = text.replace(deposit_url, "").strip() if deposit_url else text.strip()
            amount_digits = re.sub(r"\D+", "", amount_raw)
            amount_display = f"{int(amount_digits):,} руб.".replace(",", " ") if amount_digits else amount_raw
            apt_title = APARTMENTS.get(target["apt_id"], {}).get("title", target["apt_id"])
            GUEST_AWAITING_PAYMENT[target["guest_id"]] = {
                "apt_id": target["apt_id"],
                "full_name": target["guest_name"],
                "phone": target["phone"],
                "amount": amount_display,
                "deposit_url": deposit_url,
            }
            pay_lines = [
                "Для завершения заселения и получения кода от двери, пожалуйста, оплатите остаток за аренду:",
                f"• Сумма к оплате: {amount_display}",
                f"• Перевод по СБП: {LANDLORD['phone']}",
                "• Банк: Т-Банк (получатель: Владимир Сергеевич К.)",
            ]
            if deposit_url:
                pay_lines.append(
                    f"\n🔐 Возвратный залог (оплачивается по ссылке, вернём после проверки квартиры при выезде):\n{deposit_url}"
                )
            pay_lines.append(
                "\nПосле перевода нажмите кнопку «✅ Я оплатил» ниже (или пришлите скриншот чека прямо сюда)."
            )
            try:
                bot.send_message(
                    user_id=target["guest_id"],
                    text="\n".join(pay_lines),
                    buttons=[[{"type": "callback", "text": "✅ Я оплатил", "payload": f"guest:paid:{target['apt_id']}"}]],
                )
                extra = " + ссылка на залог" if deposit_url else ""
                bot.send_message(
                    user_id=user_id,
                    text=f"✅ Запрос на оплату ({amount_display}{extra}) отправлен гостю {target['guest_name']} ({apt_title}).",
                )
            except Exception as exc:
                bot.send_message(user_id=user_id, text=f"⚠️ Не удалось отправить запрос на оплату: {exc}")
            return

        if user_id in GUEST_AWAITING_PAYMENT:
            receipt_att = next((a for a in attachments if a.get("type") in {"image", "file"}), None)
            if receipt_att:
                rtoken = (receipt_att.get("payload") or {}).get("token")
                rtype = receipt_att.get("type", "image")
                pinfo = GUEST_AWAITING_PAYMENT[user_id]
                apt_title = APARTMENTS.get(pinfo["apt_id"], {}).get("title", pinfo["apt_id"])
                bot.send_message(
                    user_id=user_id,
                    text="Чек получен и передан администратору! Как только платёж подтвердится, бот сразу пришлёт код от двери и инструкцию.",
                )
                if ADMIN_USER_ID.isdigit() and rtoken:
                    try:
                        bot.send_message(
                            user_id=int(ADMIN_USER_ID),
                            text=(
                                f"🧾 Чек об оплате!\n"
                                f"• Квартира: {apt_title}\n"
                                f"• Гость: {pinfo.get('full_name', f'user_id={user_id}')}\n"
                                f"• Телефон: {pinfo.get('phone', '—')}\n"
                                f"• Сумма: {pinfo.get('amount', '—')}"
                            ),
                            file_token=rtoken,
                            media_type=rtype,
                            buttons=[
                                [
                                    {"type": "callback", "text": "✅ Одобрить договор", "payload": f"admin:approve:{user_id}"},
                                    {"type": "callback", "text": "❌ Отклонить", "payload": f"admin:reject:{user_id}"},
                                ]
                            ],
                        )
                    except Exception as exc:
                        logger.warning("Не удалось переслать чек админу: %s", exc)
                return

        if is_admin and user_id in ADMIN_DOCS_PRICE_PENDING and text:
            if text.strip().lower() in {"/cancel", "отмена"}:
                ADMIN_DOCS_PRICE_PENDING.pop(user_id, None)
                bot.send_message(user_id=user_id, text="Оформление отчётных документов отменено.")
                return
            total_rub = parse_total_rubles(text)
            if not total_rub:
                bot.send_message(user_id=user_id, text="Не удалось распознать сумму. Введите число в рублях, например: 28500 (или /cancel).")
                return
            pending = ADMIN_DOCS_PRICE_PENDING.pop(user_id)
            gid = pending["guest_id"]
            ginfo = pending["info"]
            nights, per_night = calc_nights_and_rate(ginfo.get("checkin_date", ""), ginfo.get("checkout_date", ""), total_rub)
            due_ts = _calc_reporting_due_ts(ginfo.get("checkout_date", ""))
            bookings = load_bookings()
            rec = bookings.get(str(gid), dict(ginfo))
            rec.update({
                "reporting_docs_enabled": False,
                "reporting_total_rub": total_rub,
                "reporting_nights": nights,
                "reporting_per_night": per_night,
                "reporting_due_ts": due_ts,
                "reporting_sent": False,
            })
            bookings[str(gid)] = rec
            save_bookings(bookings)
            if gid in PENDING_APPROVALS:
                PENDING_APPROVALS[gid].update({
                    "reporting_docs_enabled": False,
                    "reporting_total_rub": total_rub,
                    "reporting_nights": nights,
                    "reporting_per_night": per_night,
                    "reporting_due_ts": due_ts,
                })
            if gid in APPROVED_GUESTS:
                APPROVED_GUESTS[gid].update({
                    "reporting_docs_enabled": False,
                    "reporting_total_rub": total_rub,
                    "reporting_nights": nights,
                    "reporting_per_night": per_night,
                    "reporting_due_ts": due_ts,
                })
            due_str = datetime.fromtimestamp(due_ts, tz=UFA_TZ).strftime("%d.%m.%Y в %H:%M")
            bot.send_message(
                user_id=user_id,
                text=(
                    f"📑 Расчёт отчётных документов готов!\n"
                    f"• Гость: {rec.get('full_name', f'id={gid}')}\n"
                    f"• Период: {rec.get('checkin_date', '—')} — {rec.get('checkout_date', '—')} ({nights} сут.)\n"
                    f"• Стоимость за 1 сутки: {format_rub(per_night)} ₽\n"
                    f"• Итого: {format_rub(total_rub, False)} ₽\n"
                    f"• Дата выезда для автоотправки: {due_str} (Уфа)\n\n"
                    "Выберите, когда отправить гостю комплект (Договор, Акт, Справка):"
                ),
                buttons=[
                    [{"type": "callback", "text": "📤 Отправить гостю сейчас", "payload": f"admin:docs_send_now:{gid}"}],
                    [{"type": "callback", "text": "📅 Отправить в день выезда (10:00)", "payload": f"admin:docs_schedule:{gid}"}],
                ],
            )
            return

        if is_admin and user_id in ADMIN_GUEST_REPLY:
            if text.strip().lower() in {"/cancel", "отмена"}:
                ADMIN_GUEST_REPLY.pop(user_id, None)
                bot.send_message(user_id=user_id, text="Ответ гостю отменён.")
                return
            att = next((a for a in attachments if a.get("type") in {"image", "file"}), None)
            if not text and not att:
                bot.send_message(user_id=user_id, text="Отправьте текст, фото или файл для ответа гостю (или нажмите «Отмена»).")
                return
            target = ADMIN_GUEST_REPLY.pop(user_id)
            t_apt_id = target.get("apt_id", "0")
            apt_title = APARTMENTS.get(t_apt_id, {}).get("title", "без привязки к квартире" if t_apt_id == "0" else t_apt_id)
            reply_text = (
                f"💬 Ответ от администратора (Владимир):\n\n{text}"
                if text
                else "💬 Ответ от администратора (Владимир):"
            )
            more_btn = [[{"type": "callback", "text": "💬 Задать ещё вопрос", "payload": f"guest:ask_admin:{t_apt_id}"}]]
            try:
                if att and (att.get("payload") or {}).get("token"):
                    bot.send_message(
                        user_id=target["guest_id"],
                        text=reply_text,
                        file_token=att["payload"]["token"],
                        media_type=att.get("type", "image"),
                        buttons=more_btn,
                    )
                else:
                    bot.send_message(user_id=target["guest_id"], text=reply_text, buttons=more_btn)
                bot.send_message(user_id=user_id, text=f"✅ Ответ отправлен гостю {target['guest_name']} ({apt_title}).")
            except Exception as exc:
                bot.send_message(user_id=user_id, text=f"⚠️ Не удалось отправить ответ гостю: {exc}")
            return

        if user_id in GUEST_SUPPORT_PENDING:
            if text.strip().lower() in {"/cancel", "отмена"}:
                GUEST_SUPPORT_PENDING.pop(user_id, None)
                bot.send_message(user_id=user_id, text="Обращение отменено.")
                return
            att = next((a for a in attachments if a.get("type") in {"image", "file"}), None)
            if not text and not att:
                bot.send_message(user_id=user_id, text="Пожалуйста, напишите ваш вопрос текстом или приложите фото/файл.")
                return
            sinfo = GUEST_SUPPORT_PENDING.pop(user_id)
            apt_id = sinfo.get("apt_id", "0")
            apt_info = APARTMENTS.get(apt_id, {})
            apt_label = f"{apt_info['title']} ({apt_info.get('address', '')})" if apt_info else "не выбрана"
            sender_uname = sender.get("username")
            uname_label = f"@{sender_uname}" if sender_uname else "—"
            sender_full = f"{sender.get('first_name', '')} {sender.get('last_name', '')}".strip()
            display_name = sinfo.get("full_name", "")
            if not display_name or display_name.startswith("user_id="):
                display_name = sender_full or f"user_id={user_id}"
            bot.send_message(
                user_id=user_id,
                text=(
                    "Ваш вопрос передан администратору Владимиру! Он ответит прямо сюда в этот чат.\n"
                    f"📞 На экстренный случай / для звонка: {LANDLORD['phone']} (Владимир)"
                ),
            )
            if ADMIN_USER_ID.isdigit():
                card = (
                    f"💬 Вопрос от гостя!\n"
                    f"• Квартира: {apt_label}\n"
                    f"• ФИО: {display_name}\n"
                    f"• Username: {uname_label}\n"
                    f"• Телефон: {sinfo.get('phone', '—')}\n\n"
                    f"Сообщение:\n{text or '(фото/файл без текста)'}"
                )
                reply_btns = [[{"type": "callback", "text": "↩️ Ответить гостю", "payload": f"admin:reply_guest:{user_id}:{apt_id}"}]]
                try:
                    if att and (att.get("payload") or {}).get("token"):
                        bot.send_message(
                            user_id=int(ADMIN_USER_ID),
                            text=card,
                            file_token=att["payload"]["token"],
                            media_type=att.get("type", "image"),
                            buttons=reply_btns,
                        )
                    else:
                        bot.send_message(user_id=int(ADMIN_USER_ID), text=card, buttons=reply_btns)
                except Exception as exc:
                    logger.warning("Не удалось переслать вопрос гостя админу: %s", exc)
            return

        if is_admin and user_id in ADMIN_LINK_REPLY and text:
            if text.strip().lower() in {"/cancel", "отмена"}:
                ADMIN_LINK_REPLY.pop(user_id, None)
                bot.send_message(user_id=user_id, text="Отправка ссылки отменена.")
                return
            target = ADMIN_LINK_REPLY.pop(user_id)
            apt_title = APARTMENTS.get(target["apt_id"], {}).get("title", target["apt_id"])
            try:
                bot.send_message(
                    user_id=target["guest_id"],
                    text=(
                        f"🔑 Ваша свежая ссылка на домофон/шлагбаум ({apt_title}):\n\n"
                        f"{text}\n\n"
                        "Если ссылка перестанет работать через 24 часа — нажмите кнопку запроса ещё раз."
                    ),
                )
                bot.send_message(
                    user_id=user_id,
                    text=f"✅ Ссылка отправлена гостю {target['guest_name']} ({apt_title}).",
                )
            except Exception as exc:
                bot.send_message(
                    user_id=user_id,
                    text=f"⚠️ Не удалось отправить ссылку гостю {target['guest_name']}: {exc}",
                )
            return

        if is_admin and text.strip().lower() in {"/help", "/admin", "/commands"}:
            bot.send_message(
                user_id=user_id,
                text=(
                    "⚙️ Панель администратора (доступно только вам)\n\n"
                    "📄 Документы и гости:\n"
                    "• /testdocs [1..5] — тест отчётных документов (Договор, Акт, Справка)\n"
                    "• /testtrash [1..5] — тест вечернего напоминания (видео мусорки + кнопки выезда)\n"
                    "• /privet1..5 — текст приветствия гостю для копирования\n"
                    "• /excel — скачать Excel-таблицу гостей (без паспорта)\n"
                    "• /contracts [ГГГГ-ММ] — архив подписанных договоров\n\n"
                    "🔐 Замки и медиа:\n"
                    "• /locks — список замков TTLock и их lockId\n"
                    "• /cleanlocks — проверить и удалить истёкшие коды (>24 ч; авто — раз в сутки в 04:00)\n"
                    "• /delcode — срочно удалить действующий код гостя (досрочный выезд)\n"
                    "• /setvideo 1..5 — загрузить видео/фото инструкции\n"
                    "• /videos — сколько видео сохранено по каждой квартире\n"
                    "• /clearvideo 1..5 — удалить видео квартиры\n"
                    "• /settrash zh|grand|a — видео мусорных контейнеров\n"
                    "• /done — завершить загрузку\n\n"
                    "🗺 Гид по Уфе:\n"
                    "• /setafisha | /clearafisha — обновить / сбросить афишу\n"
                    "• /setsight | /clearsights — добавить / очистить достопримечательности"
                ),
                buttons=[
                    [{"type": "callback", "text": "📑 Тест отчётных док-тов", "payload": "admin:open_testdocs"}],
                    [{"type": "callback", "text": "👋 Приветствие гостю (1–5)", "payload": "admin:open_privet"}],
                    [{"type": "callback", "text": "📊 Скачать таблицу гостей", "payload": "admin:open_excel"}],
                    [{"type": "callback", "text": "🧹 Очистка кодов TTLock", "payload": "admin:cleanlocks_preview"}],
                    [{"type": "callback", "text": "🔑 Удалить код гостя", "payload": "admin:delcode_menu"}],
                    [{"type": "callback", "text": "🗑 Тест напоминания о мусоре", "payload": "admin:open_testtrash"}],
                ],
            )
            return

        if is_admin and text.strip().lower() == "/delcode":
            bot.send_message(user_id=user_id, text="Загружаю действующие и будущие временные коды TTLock...")
            try:
                items = find_active_or_future_ttlock_passcodes()
                if not items:
                    bot.send_message(user_id=user_id, text="Действующих или будущих временных кодов (type=3) не найдено.")
                    return
                btns = []
                for it in items[:25]:
                    short_alias = it["lock_alias"][:14]
                    short_name = it["name"][:18]
                    label = f"🔑 {short_name} · {short_alias} (до {it['end_str']})"
                    btns.append([{"type": "callback", "text": label[:60], "payload": f"admin:delcode_ask:{it['lock_id']}:{it['pwd_id']}"}])
                bot.send_message(
                    user_id=user_id,
                    text=(
                        f"Выберите код гостя, который нужно срочно удалить (показано {len(btns)} из {len(items)}):\n"
                        "Постоянные коды (type=2) здесь скрыты и защищены."
                    ),
                    buttons=btns,
                )
            except Exception as exc:
                logger.exception("Ошибка в /delcode: %s", exc)
                bot.send_message(user_id=user_id, text=f"Не удалось загрузить коды TTLock: {exc}")
            return

        if is_admin and text.strip().lower() == "/cleanlocks":
            bot.send_message(user_id=user_id, text="Проверяю замки TTLock на истёкшие временные коды (старше 24 ч)...")
            try:
                res = find_expired_ttlock_passcodes(max_age_hours=24)
                items = res["items"]
                if not items:
                    bot.send_message(user_id=user_id, text="✅ На всех замках нет истёкших временных кодов старше 24 часов — чистить нечего.")
                    return
                lines = [f"🧹 Найдено истёкших временных кодов (старше 24 ч): {len(items)} шт.\n"]
                for info in res["per_lock"]:
                    lines.append(f"• {info['lock_alias']}: {info['count']} шт.")
                    for s in info["samples"]:
                        lines.append(f"   — {s['name']} (до {s['end_str']})")
                lines.append("\nПостоянные коды (type=2), действующие и будущие НЕ будут затронуты.")
                bot.send_message(
                    user_id=user_id,
                    text="\n".join(lines)[:3800],
                    buttons=[
                        [{"type": "callback", "text": f"🗑 Удалить истёкшие ({len(items)} шт.)", "payload": "admin:cleanlocks_confirm"}],
                    ],
                )
            except Exception as exc:
                logger.exception("Ошибка в /cleanlocks: %s", exc)
                bot.send_message(user_id=user_id, text=f"Не удалось проверить замки TTLock: {exc}")
            return

        if is_admin and text.strip().lower().startswith("/testtrash"):
            parts_tt = text.strip().split()
            apt_id_t = parts_tt[1].strip() if len(parts_tt) > 1 else ""
            if apt_id_t in APARTMENTS:
                try:
                    _send_test_eve_reminder(bot, user_id, apt_id_t)
                except Exception as exc:
                    bot.send_message(user_id=user_id, text=f"Ошибка тестовой отправки: {exc}")
            else:
                btns_tt = [
                    [{"type": "callback", "text": f"{aid_t}. {apt_t['title']}", "payload": f"admin:testtrash:{aid_t}"}]
                    for aid_t, apt_t in APARTMENTS.items()
                ]
                bot.send_message(
                    user_id=user_id,
                    text="Выберите квартиру для теста напоминания (видео мусорки + кнопки выезда/продления):",
                    buttons=btns_tt,
                )
            return

        if is_admin and text.strip().lower().startswith("/testdocs"):
            parts_td = text.strip().split()
            apt_id_t = parts_td[1].strip() if len(parts_td) > 1 else ""
            if apt_id_t in APARTMENTS:
                apt_title_t = APARTMENTS[apt_id_t]["title"]
                bot.send_message(user_id=user_id, text=f"Формирую тестовый комплект для «{apt_title_t}» (Договор, Акт, Справка)...")
                try:
                    sample = _sample_reporting_data(apt_id_t)
                    send_reporting_docs_bundle(
                        bot,
                        user_id,
                        sample,
                        header_text=(
                            f"🧪 Тестовый комплект для «{apt_title_t}»:\n"
                            f"• Адрес: {APARTMENTS[apt_id_t]['address']}\n"
                            f"• Период: {sample['checkin_date']} — {sample['checkout_date']} (5 сут.)\n"
                            f"• Сумма: 28 500 ₽ → бот сам посчитал 5 700,00 ₽/сут."
                        ),
                    )
                except Exception as exc:
                    logger.exception("Ошибка в /testdocs: %s", exc)
                    bot.send_message(user_id=user_id, text=f"Не удалось сформировать тестовые документы: {exc}")
            else:
                btns_td = [
                    [{"type": "callback", "text": f"{aid_t}. {apt_t['title']}", "payload": f"admin:testdocs:{aid_t}"}]
                    for aid_t, apt_t in APARTMENTS.items()
                ]
                bot.send_message(
                    user_id=user_id,
                    text="Выберите квартиру для тестовой отправки отчётных документов (или введите /testdocs 1..5):",
                    buttons=btns_td,
                )
            return

        if is_admin and text.strip().lower() in {"/privet", "/privet1", "/privet2", "/privet3", "/privet4", "/privet5"}:
            cmd_p = text.strip().lower()
            if cmd_p == "/privet":
                lines_p = ["Отправьте нужную команду, чтобы получить текст для гостя:"]
                for aid_p, apt_p in APARTMENTS.items():
                    lines_p.append(f"• /privet{aid_p} — {apt_p['title']}")
                bot.send_message(user_id=user_id, text="\n".join(lines_p))
            else:
                aid_p = cmd_p[-1]
                bot.send_message(user_id=user_id, text=build_guest_greeting_text(aid_p))
            return

        if is_admin and text.strip().lower() == "/excel":
            target_file = GUESTS_XLSX_PATH if GUESTS_XLSX_PATH.exists() else (GUESTS_CSV_PATH if GUESTS_CSV_PATH.exists() else None)
            if not target_file:
                bot.send_message(user_id=user_id, text="Таблица гостей пока пуста — она создастся автоматически после первого подписанного договора.")
                return
            try:
                bot.send_pdf_with_retry(
                    user_id=user_id,
                    text=f"📊 Актуальная таблица гостей ({target_file.name}).",
                    file_path=target_file,
                )
            except Exception as exc:
                bot.send_message(user_id=user_id, text=f"Не удалось отправить таблицу: {exc}")
            return

        if is_admin and text.strip().lower().startswith("/contracts"):
            parts = text.strip().split()
            if len(parts) >= 2:
                month_arg = parts[1].strip()
                if not re.match(r"^\d{4}-\d{2}$", month_arg):
                    bot.send_message(user_id=user_id, text="Укажите месяц в формате ГГГГ-ММ, например: /contracts 2026-12")
                    return
                target_dir = CONTRACTS_DIR / month_arg
                pdfs = sorted(target_dir.glob("*.pdf")) if target_dir.exists() else []
                if not pdfs:
                    bot.send_message(user_id=user_id, text=f"За {month_arg} сохранённых подписанных договоров не найдено.")
                    return
                zip_path = OUTPUT_DIR / f"contracts_{month_arg}.zip"
                with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
                    for pdf_file in pdfs:
                        zf.write(pdf_file, arcname=pdf_file.name)
                try:
                    bot.send_pdf_with_retry(
                        user_id=user_id,
                        text=f"📁 Архив подписанных договоров за {month_arg} ({len(pdfs)} шт.).",
                        file_path=zip_path,
                    )
                except Exception as exc:
                    bot.send_message(user_id=user_id, text=f"Не удалось отправить архив: {exc}")
                return
            # Без аргумента — сводка по месяцам и последние 10 договоров
            months = sorted([d for d in CONTRACTS_DIR.iterdir() if d.is_dir()], reverse=True)
            if not months:
                bot.send_message(user_id=user_id, text="Архив подписанных договоров пока пуст (папка: /app/data/contracts/).")
                return
            all_pdfs = []
            lines = ["📁 Архив подписанных договоров (/app/data/contracts/):"]
            for md in months:
                pdfs = sorted(md.glob("*.pdf"), reverse=True)
                if pdfs:
                    lines.append(f"• {md.name}: {len(pdfs)} шт.")
                    all_pdfs.extend(pdfs)
            if not all_pdfs:
                bot.send_message(user_id=user_id, text="Архив подписанных договоров пока пуст.")
                return
            all_pdfs.sort(key=lambda f: f.name, reverse=True)
            lines.append("\nПоследние договоры:")
            for f in all_pdfs[:10]:
                kb = max(1, f.stat().st_size // 1024)
                lines.append(f"• {f.name} ({kb} КБ)")
            lines.append("\nЧтобы скачать ZIP за месяц, отправьте: /contracts ГГГГ-ММ")
            bot.send_message(user_id=user_id, text="\n".join(lines))
            return

        if is_admin and text.strip().lower() == "/setsight":
            ADMIN_SIGHT_UPLOAD[user_id] = True
            bot.send_message(
                user_id=user_id,
                text=(
                    "Присылайте фото достопримечательностей Уфы с короткой подписью (название + 1–2 строки описания).\n"
                    "Когда закончите — отправьте /done."
                ),
            )
            return

        if is_admin and text.strip().lower() == "/clearsights":
            save_sights([])
            bot.send_message(user_id=user_id, text="🗑 Список фото достопримечательностей очищен.")
            return

        if is_admin and text.strip().lower() == "/setafisha":
            ADMIN_AFISHA_EDIT[user_id] = True
            bot.send_message(
                user_id=user_id,
                text="Вставьте и отправьте сюда свежий текст афиши Уфы (для отмены — /cancel).",
            )
            return

        if is_admin and text.strip().lower() == "/clearafisha":
            if AFISHA_DB_PATH.exists():
                AFISHA_DB_PATH.unlink()
            bot.send_message(user_id=user_id, text="✅ Афиша сброшена к встроенной подборке.")
            return

        if is_admin and text.strip().lower().startswith("/settrash"):
            parts = text.strip().split(maxsplit=1)
            grp = parts[1].strip().lower() if len(parts) > 1 else ""
            if grp not in TRASH_GROUP_LABELS:
                bot.send_message(
                    user_id=user_id,
                    text=(
                        "Укажите дом после команды:\n"
                        "• /settrash zh — 156Ж (Жквартира и Жстудия)\n"
                        "• /settrash grand — Grand&Grand (Ибрагимова, 90/2)\n"
                        "• /settrash a — 156А (Черника и Оливка)"
                    ),
                )
                return
            ADMIN_TRASH_UPLOAD[user_id] = grp
            bot.send_message(
                user_id=user_id,
                text=f"Отправьте видео расположения мусорных контейнеров для «{TRASH_GROUP_LABELS[grp]}» (для отмены — /cancel).",
            )
            return

        if is_admin and text.strip().lower() == "/videos":
            all_v = load_apartment_videos()
            lines = ["Сохранённые видеоинструкции:"]
            for aid, apt in APARTMENTS.items():
                lines.append(f"• {aid}. {apt['title']}: {len(all_v.get(aid, []))} шт.")
            bot.send_message(user_id=user_id, text="\n".join(lines))
            return

        if is_admin and text.strip().lower().startswith("/setvideo"):
            parts = text.strip().split()
            if len(parts) < 2 or parts[1] not in APARTMENTS:
                bot.send_message(user_id=user_id, text="Укажите номер квартиры от 1 до 5, например: /setvideo 1")
                return
            apt_id = parts[1]
            ADMIN_VIDEO_UPLOAD[user_id] = apt_id
            bot.send_message(
                user_id=user_id,
                text=(
                    f"Режим загрузки видео для «{APARTMENTS[apt_id]['title']}».\n"
                    "Отправьте одно или несколько видео (можно с подписью в тексте сообщения). Когда закончите — нажмите «Готово»."
                ),
                buttons=[[{"type": "callback", "text": "✅ Готово", "payload": "video:done"}]],
            )
            return

        if is_admin and text.strip().lower().startswith("/clearvideo"):
            parts = text.strip().split()
            if len(parts) < 2 or parts[1] not in APARTMENTS:
                bot.send_message(user_id=user_id, text="Укажите номер квартиры от 1 до 5, например: /clearvideo 1")
                return
            apt_id = parts[1]
            all_v = load_apartment_videos()
            all_v[apt_id] = []
            save_apartment_videos(all_v)
            bot.send_message(user_id=user_id, text=f"Видео для «{APARTMENTS[apt_id]['title']}» очищены.")
            return

        if text.strip().lower() == "/locks" and ADMIN_USER_ID.isdigit() and str(user_id) == ADMIN_USER_ID:
            if not ttlock_client.is_configured:
                bot.send_message(
                    user_id=user_id,
                    text=(
                        "TTLock пока не настроен. Добавьте в Переменные окружения на Bothost:\n"
                        "TTLOCK_CLIENT_ID, TTLOCK_CLIENT_SECRET, TTLOCK_USERNAME, TTLOCK_PASSWORD"
                    ),
                )
                return
            try:
                locks = ttlock_client.list_locks()
                if not locks:
                    bot.send_message(user_id=user_id, text="В аккаунте TTLock не найдено ни одного замка.")
                    return
                lines = ["Список ваших замков TTLock (используйте lockId для TTLOCK_LOCK_IDS_1..5):"]
                for lk in locks:
                    name = lk.get("lockAlias") or lk.get("lockName") or "Без названия"
                    lid = lk.get("lockId")
                    bat = lk.get("electricQuantity", "?")
                    gw = "шлюз ОК" if lk.get("hasGateway") == 1 else "НЕТ шлюза"
                    lines.append(f"• {name} — lockId: {lid} ({bat}%, {gw})")
                bot.send_message(user_id=user_id, text="\n".join(lines))
            except Exception as exc:
                bot.send_message(user_id=user_id, text=f"Ошибка запроса замков TTLock: {exc}")
            return

        if user_id in GUEST_FEEDBACK_PENDING and text and text.lower() not in {"/start", "старт", "начать", "договор"}:
            fb = GUEST_FEEDBACK_PENDING.pop(user_id)
            apt_title = APARTMENTS.get(fb["apt_id"], {}).get("title", fb["apt_id"])
            bot.send_message(
                user_id=user_id,
                text=(
                    "Спасибо, что написали! Ваше сообщение уже передано руководителю Владимиру. "
                    "Обязательно учтём это, чтобы становиться лучше. Хорошего вам дня! 🙏"
                ),
            )
            if ADMIN_USER_ID.isdigit():
                try:
                    bot.send_message(
                        user_id=int(ADMIN_USER_ID),
                        text=(
                            f"⚠️ Отзыв гостя ({fb['score']}/5) — что улучшить:\n"
                            f"• Квартира: {apt_title}\n"
                            f"• Гость: {fb['full_name']}\n"
                            f"• Телефон: {fb['phone']}\n"
                            f"• Сервис: {fb['booking_source']}\n"
                            f"• Даты: {fb['dates']}\n\n"
                            f"Комментарий:\n{text}"
                        ),
                    )
                except Exception as exc:
                    logger.warning("Не удалось переслать отзыв админу: %s", exc)
            return

        if text.lower() in {"/start", "старт", "начать", "договор", "отмена"}:
            start_apartment_menu(bot, user_id, sender.get("first_name", ""))
            return

        session = USER_SESSIONS.get(user_id)
        if not session:
            start_apartment_menu(bot, user_id, sender.get("first_name", ""))
            return

        step = session.get("step")
        is_edit = bool(session.get("edit_mode"))

        if step == "consent":
            bot.send_message(
                user_id=user_id,
                text="Нажмите кнопку «Принимаю оферту и согласие» выше, чтобы перейти к заполнению договора.",
            )
            return

        if step == "full_name":
            if len(text) < 5 or len(text.split()) < 2:
                bot.send_message(user_id=user_id, text="Пожалуйста, укажите фамилию и имя (желательно ФИО полностью):")
                return
            session["full_name"] = text
            if is_edit:
                show_confirmation(bot, user_id, session)
            else:
                session["step"] = "passport"
                bot.send_message(user_id=user_id, text="Шаг 2 из 8. Укажите серию и номер паспорта (например: 8012 345678):")

        elif step == "passport":
            compact = re.sub(r"\s+", "", text)
            if len(compact) < 6:
                bot.send_message(user_id=user_id, text="Пожалуйста, укажите серию и номер паспорта полностью (например: 8012 345678):")
                return
            digits_only = re.sub(r"\D", "", text)
            if len(digits_only) == 10 and len(compact) == 10:
                session["passport"] = f"{digits_only[:4]} {digits_only[4:]}"
            else:
                session["passport"] = text.strip()
            if is_edit:
                show_confirmation(bot, user_id, session)
            else:
                session["step"] = "passport_photo"
                bot.send_message(
                    user_id=user_id,
                    text=(
                        "Шаг 3 из 8. Пришлите, пожалуйста, скриншот ваучера бронирования с сервиса "
                        "(Авито, Суточно, Островок и т.п.).\n"
                        "Если бронировали напрямую — нажмите кнопку ниже:"
                    ),
                    buttons=[[{"type": "callback", "text": "🤝 Бронь напрямую", "payload": "guest:direct_booking"}]],
                )

        elif step == "passport_photo":
            media_att = next((a for a in attachments if a.get("type") in {"image", "file"}), None)
            if not media_att:
                bot.send_message(
                    user_id=user_id,
                    text="Прикрепите скриншот ваучера бронирования (фото или файл) либо нажмите кнопку «🤝 Бронь напрямую».",
                )
                return
            token = (media_att.get("payload") or {}).get("token")
            if not token:
                bot.send_message(user_id=user_id, text="Не удалось прочитать файл, попробуйте отправить фото ещё раз.")
                return
            session["passport_photo_token"] = token
            session["passport_photo_type"] = media_att["type"]
            session["direct_booking"] = False
            if is_edit:
                show_confirmation(bot, user_id, session)
            else:
                session["step"] = "checkin_date"
                bot.send_message(user_id=user_id, text="Шаг 4 из 8. Укажите дату заезда (например: 15.12.2026):")

        elif step == "checkin_date":
            dt = parse_date(text)
            if not dt:
                bot.send_message(user_id=user_id, text="Неверный формат даты. Введите дату заезда в формате ДД.ММ.ГГГГ (например: 16.12.2026):")
                return
            today_ufa = datetime.now(UFA_TZ).date()
            if dt.date() < today_ufa:
                bot.send_message(
                    user_id=user_id,
                    text=(
                        f"Ошибка: дата заезда ({dt.strftime('%d.%m.%Y')}) не может быть в прошлом "
                        f"(сегодня {today_ufa.strftime('%d.%m.%Y')}). Укажите дату заезда сегодня или позже:"
                    ),
                )
                return
            session["checkin_date"] = dt.strftime("%d.%m.%Y")
            if is_edit:
                out_dt = parse_date(session.get("checkout_date", ""))
                if out_dt and out_dt <= dt:
                    session["step"] = "checkout_date"
                    bot.send_message(
                        user_id=user_id,
                        text=f"Дата выезда ({out_dt.strftime('%d.%m.%Y')}) раньше или совпадает с новой датой заезда. Введите новую дату выезда:",
                    )
                else:
                    show_confirmation(bot, user_id, session)
            else:
                session["step"] = "checkout_date"
                bot.send_message(user_id=user_id, text="Шаг 5 из 8. Укажите дату выезда (например: 18.12.2026):")

        elif step == "checkout_date":
            dt = parse_date(text)
            if not dt:
                bot.send_message(user_id=user_id, text="Неверный формат даты. Введите дату выезда в формате ДД.ММ.ГГГГ (например: 18.12.2026):")
                return
            in_dt = parse_date(session.get("checkin_date", ""))
            if in_dt and dt <= in_dt:
                bot.send_message(
                    user_id=user_id,
                    text=(
                        f"Ошибка: дата выезда ({dt.strftime('%d.%m.%Y')}) не может быть раньше или равна дате заезда "
                        f"({in_dt.strftime('%d.%m.%Y')}). Укажите правильную дату выезда:"
                    ),
                )
                return
            session["checkout_date"] = dt.strftime("%d.%m.%Y")
            if is_edit:
                show_confirmation(bot, user_id, session)
            else:
                session["step"] = "booking_source"
                show_booking_source_buttons(bot, user_id)

        elif step == "booking_source":
            session["booking_source"] = text
            if is_edit:
                show_confirmation(bot, user_id, session)
            else:
                session["step"] = "price"
                bot.send_message(
                    user_id=user_id,
                    text="Шаг 7 из 8. Укажите общую стоимость проживания в рублях (как в сервисе бронирования, например: 12000):",
                )

        elif step == "price":
            price_str = normalize_price(text)
            if not price_str:
                bot.send_message(user_id=user_id, text="Пожалуйста, введите стоимость числом (например: 12000):")
                return
            session["price"] = price_str
            if is_edit:
                show_confirmation(bot, user_id, session)
            else:
                session["step"] = "email"
                bot.send_message(
                    user_id=user_id,
                    text="Шаг 8 из 8. Укажите ваш e-mail (электронную почту, например: name@mail.ru):",
                    buttons=[[{"type": "callback", "text": "Пропустить", "payload": "email:skip"}]],
                )

        elif step == "email":
            email_val = normalize_email(text)
            if not email_val:
                bot.send_message(
                    user_id=user_id,
                    text="Похоже, адрес указан с опечаткой. Введите корректный e-mail (например: name@mail.ru) или нажмите «Пропустить»:",
                    buttons=[[{"type": "callback", "text": "Пропустить", "payload": "email:skip"}]],
                )
                return
            session["email"] = email_val
            show_confirmation(bot, user_id, session)

        elif step == "confirm":
            bot.send_message(user_id=user_id, text="Нажмите кнопку «Сформировать договор PDF», «Изменить поле» или «Заполнить заново» выше.")

        elif step == "awaiting_signature":
            bot.send_message(
                user_id=user_id,
                text="Чтобы подписать договор, нажмите кнопку «Подписать (подтвердить номер)» под PDF-файлом выше.",
            )


from reportlab.lib.enums import TA_CENTER, TA_LEFT
from reportlab.platypus import Image as RLImage

# ==============================================================================
# ОТЧЁТНЫЕ ДОКУМЕНТЫ (ДОГОВОР, АКТ, СПРАВКА О ПРОЖИВАНИИ)
# ==============================================================================
REPORTING_LANDLORD = {
    "name": "Индивидуальный предприниматель Канунников Владимир Сергеевич",
    "short_name": "ИП Канунников В.С.",
    "inn": "771001284350",
    "ogrnip": "322028000156504",
    "address": "450006, Респ. Башкортостан, г. Уфа, ул. Пархоменко, д. 133/5, кв. 88",
    "phone": "+7 (927) 337-94-36",
    "email": "ufakvartiravip@gmail.com",
    "site": "https://igosti.ru",
    # Паспортные данные Арендодателя НЕ храним в коде GitHub — при необходимости задайте переменную окружения LANDLORD_PASSPORT
    "passport": os.getenv("LANDLORD_PASSPORT", "").strip(),
}

REPORTING_APT_META: Dict[str, Dict[str, str]] = {
    "1": {
        "rooms_label": "двухкомнатные апартаменты",
        "rooms_prep": "апартаментах",
        "short_address": "г. Уфа, ул. Пархоменко, д. 156Ж, кв. 92",
        "ownership_ref": "",
    },
    "2": {
        "rooms_label": "апартаменты-студия",
        "rooms_prep": "апартаментах",
        "short_address": "г. Уфа, ул. Пархоменко, д. 156Ж, кв. 92",
        "ownership_ref": "",
    },
    "3": {
        "rooms_label": "однокомнатные апартаменты",
        "rooms_prep": "апартаментах",
        "short_address": "г. Уфа, б-р Ибрагимова, д. 90/2, кв. 476",
        "ownership_ref": "02:55:010503:1017-02/372/2023-1",
    },
    "4": {
        "rooms_label": "апартаменты-студия",
        "rooms_prep": "апартаментах",
        "short_address": "г. Уфа, ул. Пархоменко, д. 156А, кв. 4",
        "ownership_ref": "",
    },
    "5": {
        "rooms_label": "апартаменты-студия",
        "rooms_prep": "апартаментах",
        "short_address": "г. Уфа, ул. Пархоменко, д. 156А, кв. 4",
        "ownership_ref": "",
    },
}

ADMIN_DOCS_PRICE_PENDING: Dict[int, Dict[str, Any]] = {}


def _find_reporting_asset(filename: str) -> Optional[Path]:
    """Ищет PNG-ассет (печать, подпись, логотип) рядом со скриптом или в DATA_DIR."""
    base_dir = Path(__file__).resolve().parent
    candidates = [
        base_dir / "assets" / filename,
        base_dir / filename,
        DATA_DIR / "assets" / filename,
        DATA_DIR / filename,
    ]
    for p in candidates:
        if p.exists() and p.is_file():
            return p
    return None


def _parse_ru_date(date_str: str) -> Optional[datetime]:
    s = (date_str or "").strip()
    for fmt in ("%d.%m.%Y", "%d.%m.%y", "%Y-%m-%d"):
        try:
            return datetime.strptime(s, fmt)
        except Exception:
            continue
    return None


def parse_total_rubles(text: str) -> Optional[int]:
    """Извлекает целую сумму в рублях из ввода админа ('28500', '28 500 ₽', '28500,00')."""
    raw = (text or "").strip().lower()
    raw = raw.replace("руб.", "").replace("руб", "").replace("₽", "").replace(" ", "").replace(" ", "")
    if "," in raw:
        raw = raw.split(",", 1)[0]
    if "." in raw:
        left, right = raw.split(".", 1)
        if len(right) <= 2:
            raw = left
        else:
            raw = left + right
    digits = re.sub(r"[^0-9]", "", raw)
    if not digits:
        return None
    val = int(digits)
    return val if val > 0 else None


def calc_nights_and_rate(checkin_str: str, checkout_str: str, total_rub: float) -> tuple[int, float]:
    """Считает количество суток (минимум 1) и стоимость одних суток."""
    ci = _parse_ru_date(checkin_str)
    co = _parse_ru_date(checkout_str)
    if ci and co:
        nights = max(1, (co.date() - ci.date()).days)
    else:
        nights = 1
    per_night = round(float(total_rub) / nights, 2)
    return nights, per_night


def format_rub(value: float, with_kopecks: bool = True) -> str:
    if with_kopecks:
        return f"{float(value):,.2f}".replace(",", " ").replace(".", ",")
    return f"{int(round(float(value))):,}".replace(",", " ")


def rubles_to_words(amount: int) -> str:
    """Переводит целую сумму в рублях в сумму прописью на русском языке."""
    n = int(round(amount))
    if n == 0:
        return "Ноль рублей"

    units_m = ["", "один", "два", "три", "четыре", "пять", "шесть", "семь", "восемь", "девять"]
    units_f = ["", "одна", "две", "три", "четыре", "пять", "шесть", "семь", "восемь", "девять"]
    teens = [
        "десять", "одиннадцать", "двенадцать", "тринадцать", "четырнадцать",
        "пятнадцать", "шестнадцать", "семнадцать", "восемнадцать", "девятнадцать",
    ]
    tens = ["", "", "двадцать", "тридцать", "сорок", "пятьдесят", "шестьдесят", "семьдесят", "восемьдесят", "девяносто"]
    hundreds = ["", "сто", "двести", "триста", "четыреста", "пятьсот", "шестьсот", "семьсот", "восемьсот", "девятьсот"]

    def plural(num: int, forms: tuple[str, str, str]) -> str:
        num = abs(num) % 100
        if 11 <= num <= 19:
            return forms[2]
        last = num % 10
        if last == 1:
            return forms[0]
        if 2 <= last <= 4:
            return forms[1]
        return forms[2]

    def triad_words(val: int, female: bool = False) -> list[str]:
        res: list[str] = []
        h = val // 100
        t = (val % 100) // 10
        u = val % 10
        if h:
            res.append(hundreds[h])
        if t == 1:
            res.append(teens[u])
        else:
            if t:
                res.append(tens[t])
            if u:
                res.append((units_f if female else units_m)[u])
        return res

    groups = [
        (1_000_000_000, False, ("миллиард", "миллиарда", "миллиардов")),
        (1_000_000, False, ("миллион", "миллиона", "миллионов")),
        (1_000, True, ("тысяча", "тысячи", "тысяч")),
        (1, False, ("рубль", "рубля", "рублей")),
    ]
    parts: list[str] = []
    rem = n
    for div, is_fem, forms in groups:
        chunk = rem // div
        rem %= div
        if chunk > 0:
            parts.extend(triad_words(chunk, female=is_fem))
            parts.append(plural(chunk, forms))
        elif div == 1:
            parts.append(plural(n, forms))
    text = " ".join(parts).strip()
    return text[0].upper() + text[1:] if text else "Ноль рублей"


def _calc_reporting_due_ts(checkout_str: str) -> float:
    """Возвращает unix-timestamp отправки отчётных документов: день выезда в 10:00 (Уфа)."""
    co = _parse_ru_date(checkout_str)
    if not co:
        co = datetime.now(UFA_TZ) + timedelta(days=1)
    due_dt = datetime(co.year, co.month, co.day, 10, 0, 0, tzinfo=UFA_TZ)
    return due_dt.timestamp()


def _ru_month_genitive(month: int) -> str:
    names = [
        "", "января", "февраля", "марта", "апреля", "мая", "июня",
        "июля", "августа", "сентября", "октября", "ноября", "декабря",
    ]
    return names[month] if 1 <= month <= 12 else ""


def _format_ru_long_date(dt: datetime) -> str:
    return f"«{dt.day:02d}» {_ru_month_genitive(dt.month)} {dt.year} г."


def _reporting_doc_number(data: Dict[str, Any]) -> str:
    co = _parse_ru_date(data.get("checkout_date", "")) or datetime.now(UFA_TZ)
    ci = _parse_ru_date(data.get("checkin_date", "")) or co
    return f"{ci.strftime('%d%m')}-{co.strftime('%d%m%y')}"


def _draw_stamp_and_sig(
    canvas,
    stamp_x: float,
    stamp_y: float,
    stamp_size: float,
    sig_x: float,
    sig_y: float,
    sig_w: float,
    sig_h: float,
) -> None:
    stamp_path = _find_reporting_asset("stamp.png")
    sig_path = _find_reporting_asset("signature.png")
    if stamp_path:
        try:
            canvas.drawImage(str(stamp_path), stamp_x, stamp_y, width=stamp_size, height=stamp_size, mask="auto", preserveAspectRatio=True)
        except Exception:
            pass
    if sig_path:
        try:
            canvas.drawImage(str(sig_path), sig_x, sig_y, width=sig_w, height=sig_h, mask="auto", preserveAspectRatio=True)
        except Exception:
            pass


def build_reporting_contract_pdf(data: Dict[str, Any], out_path: Path, signed: bool = True) -> Path:
    """Сокращённый, вычитанный Договор краткосрочной аренды (1–2 стр., единые термины, автоподстановка)."""
    font_reg, font_bold = register_cyrillic_fonts()
    out_path.parent.mkdir(parents=True, exist_ok=True)

    apt_id = str(data.get("apt_id", "1"))
    apt = APARTMENTS.get(apt_id, {})
    meta = REPORTING_APT_META.get(apt_id, {})
    address = meta.get("short_address") or apt.get("address", "г. Уфа")
    rooms_label = meta.get("rooms_label", "апартаменты")
    ownership_ref = meta.get("ownership_ref", "")
    ci_time, co_time = get_apt_times(apt_id)

    total_rub = float(data.get("reporting_total_rub") or data.get("total_rub") or 0)
    if total_rub <= 0 and data.get("price"):
        parsed_p = parse_total_rubles(str(data["price"]))
        if parsed_p:
            total_rub = float(parsed_p)
    nights, per_night = calc_nights_and_rate(data.get("checkin_date", ""), data.get("checkout_date", ""), total_rub)
    doc_num = _reporting_doc_number(data)
    ci_dt = _parse_ru_date(data.get("checkin_date", "")) or datetime.now(UFA_TZ)
    co_dt = _parse_ru_date(data.get("checkout_date", "")) or datetime.now(UFA_TZ)
    guest_name = (data.get("full_name") or "—").strip()
    guest_phone = (data.get("phone") or "—").strip()
    guest_passport = (data.get("passport") or "").strip()
    guest_email = (data.get("email") or "").strip()

    doc = SimpleDocTemplate(
        str(out_path),
        pagesize=A4,
        leftMargin=16 * mm,
        rightMargin=16 * mm,
        topMargin=14 * mm,
        bottomMargin=14 * mm,
    )
    styles = getSampleStyleSheet()
    st_title = ParagraphStyle("RepTitle", parent=styles["Normal"], fontName=font_bold, fontSize=11.0, leading=14, alignment=TA_CENTER, spaceAfter=4)
    st_sub = ParagraphStyle("RepSub", parent=styles["Normal"], fontName=font_reg, fontSize=9.2, leading=12, alignment=TA_CENTER, spaceAfter=8)
    st_h = ParagraphStyle("RepH", parent=styles["Normal"], fontName=font_bold, fontSize=9.5, leading=12, spaceBefore=7, spaceAfter=3)
    st_p = ParagraphStyle("RepP", parent=styles["Normal"], fontName=font_reg, fontSize=8.5, leading=11.4, spaceAfter=2.5, alignment=TA_LEFT)
    st_tbl = ParagraphStyle("RepTbl", parent=styles["Normal"], fontName=font_reg, fontSize=8.0, leading=10.5)

    story = []
    story.append(Paragraph(f"ДОГОВОР КРАТКОСРОЧНОЙ АРЕНДЫ ЖИЛОГО ПОМЕЩЕНИЯ № {doc_num}", st_title))
    story.append(Paragraph(f"г. Уфа &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp; {_format_ru_long_date(ci_dt)}", st_sub))

    intro = (
        f"<b>{REPORTING_LANDLORD['name']}</b> (ИНН {REPORTING_LANDLORD['inn']}, ОГРНИП {REPORTING_LANDLORD['ogrnip']}), "
        "именуемый в дальнейшем <b>«Арендодатель»</b>, с одной стороны, и "
        f"<b>{guest_name}</b>, "
        + (f"паспорт {guest_passport}, " if guest_passport else "")
        + f"тел. {guest_phone}, именуемый(-ая) в дальнейшем <b>«Арендатор»</b>, с другой стороны, "
        "заключили настоящий Договор о нижеследующем:"
    )
    story.append(Paragraph(intro, st_p))

    story.append(Paragraph("1. ПРЕДМЕТ ДОГОВОРА И СРОК АРЕНДЫ", st_h))
    own_note = f" (запись о праве собственности в ЕГРН: {ownership_ref})" if ownership_ref else ""
    story.append(Paragraph(
        f"1.1. Арендодатель передаёт Арендатору во временное возмездное владение и пользование для проживания "
        f"изолированное жилое помещение ({rooms_label}), расположенное по адресу: <b>{address}</b>{own_note} "
        f"(далее — «Помещение»), с мебелью и бытовой техникой в исправном состоянии.",
        st_p,
    ))
    story.append(Paragraph(
        f"1.2. Срок аренды: с <b>{ci_dt.strftime('%d.%m.%Y')}</b> (заезд с {ci_time}) "
        f"по <b>{co_dt.strftime('%d.%m.%Y')}</b> (выезд до {co_time}), всего <b>{nights}</b> сут. "
        "Ранний заезд и поздний выезд согласовываются отдельно при наличии возможности.",
        st_p,
    ))

    story.append(Paragraph("2. СТОИМОСТЬ И ПОРЯДОК РАСЧЁТОВ", st_h))
    story.append(Paragraph(
        f"2.1. Стоимость проживания составляет <b>{format_rub(per_night)} руб. за 1 сутки</b>. "
        f"Общая стоимость аренды за весь период ({nights} сут.) составляет "
        f"<b>{format_rub(total_rub)} ({rubles_to_words(int(round(total_rub)))})</b>. НДС не облагается.",
        st_p,
    ))
    story.append(Paragraph(
        "2.2. Оплата производится в рублях РФ (переводом, банковской картой или безналичным расчётом). "
        "При необходимости Арендатор вносит страховой депозит, возвращаемый после проверки состояния Помещения в день выезда.",
        st_p,
    ))

    story.append(Paragraph("3. ПРАВА И ОБЯЗАННОСТИ СТОРОН", st_h))
    story.append(Paragraph(
        "3.1. <b>Арендодатель обязуется:</b> передать пригодное для проживания Помещение в согласованный срок, "
        "обеспечить доступ в него, а по запросу предоставить комплект отчётных документов (договор, акт, справку).",
        st_p,
    ))
    story.append(Paragraph(
        "3.2. <b>Арендатор обязуется:</b> использовать Помещение только для личного проживания; "
        "не сдавать его в субаренду и не проводить мероприятия/вечеринки; "
        "соблюдать тишину (в будни с 23:00 до 07:00, в выходные и праздничные дни с 23:00 до 09:00); "
        "не курить в Помещении (включая кальяны и электронные сигареты); "
        "бережно относиться к имуществу и освободить Помещение до расчётного часа.",
        st_p,
    ))

    story.append(Paragraph("4. ОТВЕТСТВЕННОСТЬ И РАЗРЕШЕНИЕ СПОРОВ", st_h))
    story.append(Paragraph(
        "4.1. Арендатор возмещает причинённый по его вине ущерб имуществу Помещения по рыночной стоимости "
        "восстановления или замены. При нарушении запрета на курение или режима тишины Арендодатель вправе "
        "удержать компенсацию из залога либо досрочно прекратить проживание.",
        st_p,
    ))
    story.append(Paragraph(
        "4.2. Все споры и претензии стороны стараются урегулировать путём переговоров. При недостижении согласия "
        "спор подлежит рассмотрению в суде в соответствии с законодательством РФ.",
        st_p,
    ))

    story.append(Paragraph("5. ЗАКЛЮЧИТЕЛЬНЫЕ ПОЛОЖЕНИЯ", st_h))
    story.append(Paragraph(
        "5.1. Договор вступает в силу с момента подписания (в том числе в электронном виде / простой электронной подписью) "
        "и действует до полного исполнения сторонами своих обязательств.",
        st_p,
    ))
    story.append(Paragraph(
        "5.2. Подписанием Договора Арендатор подтверждает согласие на обработку персональных данных "
        "для исполнения Договора в соответствии с ФЗ № 152-ФЗ.",
        st_p,
    ))

    story.append(Spacer(1, 8))
    story.append(Paragraph("6. РЕКВИЗИТЫ И ПОДПИСИ СТОРОН", st_h))

    ll_block = (
        f"<b>АРЕНДОДАТЕЛЬ:</b><br/>"
        f"{REPORTING_LANDLORD['short_name']}<br/>"
        f"ИНН {REPORTING_LANDLORD['inn']} / ОГРНИП {REPORTING_LANDLORD['ogrnip']}<br/>"
        f"Адрес: {REPORTING_LANDLORD['address']}<br/>"
        + (f"Паспорт: {REPORTING_LANDLORD['passport']}<br/>" if REPORTING_LANDLORD["passport"] else "")
        + f"Тел.: {REPORTING_LANDLORD['phone']}<br/>"
        f"E-mail: {REPORTING_LANDLORD['email']}<br/><br/>"
        "Подпись: ___________________ / Канунников В.С. /"
    )
    signed_at_str = (data.get("signed_at") or "").strip() or ci_dt.strftime("%d.%m.%Y")
    if signed:
        pep_box_contract = (
            f"<font color='#1D4ED8'><b>✓ ПОДПИСАНО ПЭП (ФЗ-63)</b></font><br/>"
            f"<font size='7.3' color='#334155'>"
            f"Подписант: {guest_name}<br/>"
            f"Тел.: {guest_phone}<br/>"
            f"Дата/время: {signed_at_str}"
            f"</font>"
        )
    else:
        pep_box_contract = (
            f"<font color='#64748B'><b>Ожидает подписания ПЭП</b></font><br/>"
            f"<font size='7.3' color='#64748B'>Черновик договора для ознакомления</font>"
        )
    guest_block = (
        f"<b>АРЕНДАТОР:</b><br/>"
        f"{guest_name}<br/>"
        + (f"Паспорт: {guest_passport}<br/>" if guest_passport else "")
        + f"Тел.: {guest_phone}<br/>"
        + (f"E-mail: {guest_email}<br/>" if guest_email else "")
        + "<br/>"
        + pep_box_contract
    )
    req_tbl = Table(
        [[Paragraph(ll_block, st_tbl), Paragraph(guest_block, st_tbl)]],
        colWidths=[89 * mm, 89 * mm],
    )
    req_tbl.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("BOX", (0, 0), (-1, -1), 0.6, colors.HexColor("#CBD5E1")),
        ("INNERGRID", (0, 0), (-1, -1), 0.6, colors.HexColor("#CBD5E1")),
        ("LEFTPADDING", (0, 0), (-1, -1), 7),
        ("RIGHTPADDING", (0, 0), (-1, -1), 7),
        ("TOPPADDING", (0, 0), (-1, -1), 6),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 16),
    ]))
    story.append(req_tbl)

    def _on_page_end(canvas, _doc):
        # Ставим печать и подпись на последней странице в блоке Арендодателя
        _draw_stamp_and_sig(
            canvas,
            stamp_x=56 * mm,
            stamp_y=28 * mm,
            stamp_size=33 * mm,
            sig_x=28 * mm,
            sig_y=36 * mm,
            sig_w=28 * mm,
            sig_h=12 * mm,
        )

    return _ensure_contract_stamp(out_path, ll_block, guest_block, doc_num, ci_dt, co_dt, address, rooms_label, ownership_ref, ci_time, co_time, nights, per_night, total_rub, guest_name, guest_phone, guest_passport, guest_email, font_reg, font_bold)


def _ensure_contract_stamp(
    out_path: Path,
    ll_block: str,
    guest_block: str,
    doc_num: str,
    ci_dt: datetime,
    co_dt: datetime,
    address: str,
    rooms_label: str,
    ownership_ref: str,
    ci_time: str,
    co_time: str,
    nights: int,
    per_night: float,
    total_rub: float,
    guest_name: str,
    guest_phone: str,
    guest_passport: str,
    guest_email: str,
    font_reg: str,
    font_bold: str,
) -> Path:
    """Гарантированно рисует печать и подпись на договоре без зависимости от pypdf."""

    # Пересобираем в 1 страницу с печатью на ней же (координаты под нижнюю часть таблицы)
    doc = SimpleDocTemplate(
        str(out_path),
        pagesize=A4,
        leftMargin=16 * mm,
        rightMargin=16 * mm,
        topMargin=14 * mm,
        bottomMargin=14 * mm,
    )
    styles = getSampleStyleSheet()
    st_title = ParagraphStyle("RT2", parent=styles["Normal"], fontName=font_bold, fontSize=11.0, leading=14, alignment=TA_CENTER, spaceAfter=4)
    st_sub = ParagraphStyle("RS2", parent=styles["Normal"], fontName=font_reg, fontSize=9.2, leading=12, alignment=TA_CENTER, spaceAfter=8)
    st_h = ParagraphStyle("RH2", parent=styles["Normal"], fontName=font_bold, fontSize=9.5, leading=12, spaceBefore=7, spaceAfter=3)
    st_p = ParagraphStyle("RP2", parent=styles["Normal"], fontName=font_reg, fontSize=8.5, leading=11.4, spaceAfter=2.5, alignment=TA_LEFT)
    st_tbl = ParagraphStyle("RTB2", parent=styles["Normal"], fontName=font_reg, fontSize=8.0, leading=10.5)

    own_note = f" (запись о праве собственности в ЕГРН: {ownership_ref})" if ownership_ref else ""
    intro = (
        f"<b>{REPORTING_LANDLORD['name']}</b> (ИНН {REPORTING_LANDLORD['inn']}, ОГРНИП {REPORTING_LANDLORD['ogrnip']}), "
        "именуемый в дальнейшем <b>«Арендодатель»</b>, с одной стороны, и "
        f"<b>{guest_name}</b>, "
        + (f"паспорт {guest_passport}, " if guest_passport else "")
        + f"тел. {guest_phone}, именуемый(-ая) в дальнейшем <b>«Арендатор»</b>, с другой стороны, "
        "заключили настоящий Договор о нижеследующем:"
    )
    story = [
        Paragraph(f"ДОГОВОР КРАТКОСРОЧНОЙ АРЕНДЫ ЖИЛОГО ПОМЕЩЕНИЯ № {doc_num}", st_title),
        Paragraph(f"г. Уфа &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp; {_format_ru_long_date(ci_dt)}", st_sub),
        Paragraph(intro, st_p),
        Paragraph("1. ПРЕДМЕТ ДОГОВОРА И СРОК АРЕНДЫ", st_h),
        Paragraph(
            f"1.1. Арендодатель передаёт Арендатору во временное возмездное владение и пользование для проживания "
            f"изолированное жилое помещение ({rooms_label}), расположенное по адресу: <b>{address}</b>{own_note} "
            f"(далее — «Помещение»), с мебелью и бытовой техникой в исправном состоянии.", st_p,
        ),
        Paragraph(
            f"1.2. Срок аренды: с <b>{ci_dt.strftime('%d.%m.%Y')}</b> (заезд с {ci_time}) "
            f"по <b>{co_dt.strftime('%d.%m.%Y')}</b> (выезд до {co_time}), всего <b>{nights}</b> сут. "
            "Ранний заезд и поздний выезд согласовываются отдельно при наличии возможности.", st_p,
        ),
        Paragraph("2. СТОИМОСТЬ И ПОРЯДОК РАСЧЁТОВ", st_h),
        Paragraph(
            f"2.1. Стоимость проживания составляет <b>{format_rub(per_night)} руб. за 1 сутки</b>. "
            f"Общая стоимость аренды за весь период ({nights} сут.) составляет "
            f"<b>{format_rub(total_rub)} ({rubles_to_words(int(round(total_rub)))})</b>. НДС не облагается.", st_p,
        ),
        Paragraph(
            "2.2. Оплата производится в рублях РФ (переводом, банковской картой или безналичным расчётом). "
            "При необходимости Арендатор вносит страховой депозит, возвращаемый после проверки состояния Помещения в день выезда.", st_p,
        ),
        Paragraph("3. ПРАВА И ОБЯЗАННОСТИ СТОРОН", st_h),
        Paragraph(
            "3.1. <b>Арендодатель обязуется:</b> передать пригодное для проживания Помещение в согласованный срок, "
            "обеспечить доступ в него, а по запросу предоставить комплект отчётных документов (договор, акт, справку).", st_p,
        ),
        Paragraph(
            "3.2. <b>Арендатор обязуется:</b> использовать Помещение только для личного проживания; "
            "не сдавать его в субаренду и не проводить мероприятия/вечеринки; "
            "соблюдать тишину (в будни с 23:00 до 07:00, в выходные и праздничные дни с 23:00 до 09:00); "
            "не курить в Помещении (включая кальяны и электронные сигареты); "
            "бережно относиться к имуществу и освободить Помещение до расчётного часа.", st_p,
        ),
        Paragraph("4. ОТВЕТСТВЕННОСТЬ И РАЗРЕШЕНИЕ СПОРОВ", st_h),
        Paragraph(
            "4.1. Арендатор возмещает причинённый по его вине ущерб имуществу Помещения по рыночной стоимости "
            "восстановления или замены. При нарушении запрета на курение или режима тишины Арендодатель вправе "
            "удержать компенсацию из залога либо досрочно прекратить проживание.", st_p,
        ),
        Paragraph(
            "4.2. Все споры и претензии стороны стараются урегулировать путём переговоров. При недостижении согласия "
            "спор подлежит рассмотрению в суде в соответствии с законодательством РФ.", st_p,
        ),
        Paragraph("5. ЗАКЛЮЧИТЕЛЬНЫЕ ПОЛОЖЕНИЯ", st_h),
        Paragraph(
            "5.1. Договор вступает в силу с момента подписания (в том числе в электронном виде / простой электронной подписью) "
            "и действует до полного исполнения сторонами своих обязательств.", st_p,
        ),
        Paragraph(
            "5.2. Подписанием Договора Арендатор подтверждает согласие на обработку персональных данных "
            "для исполнения Договора в соответствии с ФЗ № 152-ФЗ.", st_p,
        ),
        Spacer(1, 8),
        Paragraph("6. РЕКВИЗИТЫ И ПОДПИСИ СТОРОН", st_h),
    ]
    req_tbl = Table(
        [[Paragraph(ll_block, st_tbl), Paragraph(guest_block, st_tbl)]],
        colWidths=[89 * mm, 89 * mm],
    )
    req_tbl.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("BOX", (0, 0), (-1, -1), 0.6, colors.HexColor("#CBD5E1")),
        ("INNERGRID", (0, 0), (-1, -1), 0.6, colors.HexColor("#CBD5E1")),
        ("LEFTPADDING", (0, 0), (-1, -1), 7),
        ("RIGHTPADDING", (0, 0), (-1, -1), 7),
        ("TOPPADDING", (0, 0), (-1, -1), 6),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 28),
    ]))
    story.append(req_tbl)

    # Позиция печати/подписи относительно верха A4 (через Flowable-маркер)
    from reportlab.platypus import Flowable
    class _StampMarker(Flowable):
        def __init__(self):
            super().__init__()
            self.width = 0
            self.height = 0
        def draw(self):
            # Координаты локальные: левый край req_tbl = 0, низ req_tbl = 0
            stamp_path = _find_reporting_asset("stamp.png")
            sig_path = _find_reporting_asset("signature.png")
            if stamp_path:
                try:
                    self.canv.drawImage(str(stamp_path), 49 * mm, -1 * mm, width=30 * mm, height=30 * mm, mask="auto", preserveAspectRatio=True)
                except Exception:
                    pass
            if sig_path:
                try:
                    self.canv.drawImage(str(sig_path), 19 * mm, 7.5 * mm, width=26 * mm, height=11 * mm, mask="auto", preserveAspectRatio=True)
                except Exception:
                    pass
    story.append(_StampMarker())
    doc.build(story)
    return out_path


def build_reporting_act_pdf(data: Dict[str, Any], out_path: Path) -> Path:
    """1-страничный Акт выполненных работ (без опечатки 'Кракосрочная', авторасчёт суток и суммы прописью)."""
    font_reg, font_bold = register_cyrillic_fonts()
    out_path.parent.mkdir(parents=True, exist_ok=True)

    apt_id = str(data.get("apt_id", "1"))
    apt = APARTMENTS.get(apt_id, {})
    meta = REPORTING_APT_META.get(apt_id, {})
    address = meta.get("short_address") or apt.get("address", "г. Уфа")
    ci_dt = _parse_ru_date(data.get("checkin_date", "")) or datetime.now(UFA_TZ)
    co_dt = _parse_ru_date(data.get("checkout_date", "")) or datetime.now(UFA_TZ)

    total_rub = float(data.get("reporting_total_rub") or data.get("total_rub") or 0)
    nights, per_night = calc_nights_and_rate(data.get("checkin_date", ""), data.get("checkout_date", ""), total_rub)
    doc_num = _reporting_doc_number(data)
    guest_name = (data.get("full_name") or "—").strip()
    guest_phone = (data.get("phone") or "").strip()

    doc = SimpleDocTemplate(
        str(out_path),
        pagesize=A4,
        leftMargin=15 * mm,
        rightMargin=15 * mm,
        topMargin=16 * mm,
        bottomMargin=16 * mm,
    )
    styles = getSampleStyleSheet()
    st_title = ParagraphStyle("ActTitle", parent=styles["Normal"], fontName=font_bold, fontSize=14, leading=17, spaceAfter=4)
    st_p = ParagraphStyle("ActP", parent=styles["Normal"], fontName=font_reg, fontSize=9.0, leading=12.5, spaceAfter=3)
    st_b = ParagraphStyle("ActB", parent=styles["Normal"], fontName=font_bold, fontSize=9.0, leading=12.5)
    st_tbl = ParagraphStyle("ActTbl", parent=styles["Normal"], fontName=font_reg, fontSize=8.5, leading=11.0)
    st_tbl_b = ParagraphStyle("ActTblB", parent=styles["Normal"], fontName=font_bold, fontSize=8.5, leading=11.0)
    st_tbl_c = ParagraphStyle("ActTblC", parent=styles["Normal"], fontName=font_reg, fontSize=8.5, leading=11.0, alignment=TA_CENTER)
    st_tbl_r = ParagraphStyle("ActTblR", parent=styles["Normal"], fontName=font_reg, fontSize=8.5, leading=11.0, alignment=2)

    story = []
    story.append(Paragraph(f"АКТ № {doc_num} от {co_dt.strftime('%d.%m.%Y')}", st_title))
    story.append(Spacer(1, 3))

    line_tbl = Table([[""]], colWidths=[180 * mm], rowHeights=[1.6])
    line_tbl.setStyle(TableStyle([("BACKGROUND", (0, 0), (-1, -1), colors.HexColor("#111827"))]))
    story.append(line_tbl)
    story.append(Spacer(1, 8))

    parties = Table(
        [
            [
                Paragraph("Исполнитель:", st_b),
                Paragraph(
                    f"<b>{REPORTING_LANDLORD['name'].upper()}</b><br/>"
                    f"ИНН {REPORTING_LANDLORD['inn']}, ОГРНИП {REPORTING_LANDLORD['ogrnip']}<br/>"
                    f"Адрес: {REPORTING_LANDLORD['address']}, тел.: {REPORTING_LANDLORD['phone']}",
                    st_p,
                ),
            ],
            [
                Paragraph("Заказчик:", st_b),
                Paragraph(
                    f"<b>{guest_name}</b>"
                    + (f"<br/>Тел.: {guest_phone}" if guest_phone else ""),
                    st_p,
                ),
            ],
            [
                Paragraph("Основание:", st_b),
                Paragraph(f"Договор краткосрочной аренды № {doc_num} от {ci_dt.strftime('%d.%m.%Y')}", st_p),
            ],
        ],
        colWidths=[28 * mm, 152 * mm],
    )
    parties.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("TOPPADDING", (0, 0), (-1, -1), 3),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 5),
        ("LEFTPADDING", (0, 0), (-1, -1), 0),
    ]))
    story.append(parties)
    story.append(Spacer(1, 8))

    service_desc = (
        f"Краткосрочная аренда квартиры по адресу: {address}<br/>"
        f"Период проживания: {ci_dt.strftime('%d.%m.%Y')} — {co_dt.strftime('%d.%m.%Y')}"
    )
    tbl_data = [
        [
            Paragraph("№", st_tbl_b),
            Paragraph("Услуга", st_tbl_b),
            Paragraph("Кол-во", st_tbl_b),
            Paragraph("Ед.", st_tbl_b),
            Paragraph("НДС", st_tbl_b),
            Paragraph("Цена, ₽", st_tbl_b),
            Paragraph("Сумма, ₽", st_tbl_b),
        ],
        [
            Paragraph("1", st_tbl_c),
            Paragraph(service_desc, st_tbl),
            Paragraph(str(nights), st_tbl_c),
            Paragraph("сут.", st_tbl_c),
            Paragraph("Без НДС", st_tbl_c),
            Paragraph(format_rub(per_night), st_tbl_r),
            Paragraph(format_rub(total_rub), st_tbl_r),
        ],
    ]
    svc_tbl = Table(tbl_data, colWidths=[10 * mm, 79 * mm, 16 * mm, 13 * mm, 18 * mm, 22 * mm, 22 * mm])
    svc_tbl.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#F1F5F9")),
        ("GRID", (0, 0), (-1, -1), 0.7, colors.HexColor("#334155")),
        ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
        ("TOPPADDING", (0, 0), (-1, -1), 6),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 6),
        ("LEFTPADDING", (0, 0), (-1, -1), 4),
        ("RIGHTPADDING", (0, 0), (-1, -1), 4),
    ]))
    story.append(svc_tbl)
    story.append(Spacer(1, 6))

    totals = Table(
        [
            ["", Paragraph("<b>Итого:</b>", st_tbl_r), Paragraph(f"<b>{format_rub(total_rub)}</b>", st_tbl_r)],
            ["", Paragraph("Без налога (НДС):", st_tbl_r), Paragraph("—", st_tbl_r)],
            ["", Paragraph("<b>Всего к оплате:</b>", st_tbl_r), Paragraph(f"<b>{format_rub(total_rub)}</b>", st_tbl_r)],
        ],
        colWidths=[116 * mm, 38 * mm, 26 * mm],
    )
    totals.setStyle(TableStyle([
        ("TOPPADDING", (0, 0), (-1, -1), 2),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 2),
        ("RIGHTPADDING", (0, 0), (-1, -1), 4),
    ]))
    story.append(totals)
    story.append(Spacer(1, 8))

    story.append(Paragraph(
        f"Всего оказано услуг 1, на сумму <b>{format_rub(total_rub)} руб.</b>",
        st_p,
    ))
    story.append(Paragraph(f"<b>{rubles_to_words(int(round(total_rub)))}</b>", st_p))
    story.append(Spacer(1, 4))
    story.append(Paragraph(
        "Вышеперечисленные услуги оказаны в полном объеме и в установленный срок. "
        "Заказчик не имеет претензий по качеству, срокам и объемам оказанных услуг.",
        st_p,
    ))
    story.append(Spacer(1, 24))

    from reportlab.platypus import Flowable
    class _ActStamp(Flowable):
        def __init__(self):
            super().__init__()
            self.width = 0
            self.height = 0
        def draw(self):
            stamp_path = _find_reporting_asset("stamp.png")
            sig_path = _find_reporting_asset("signature.png")
            if stamp_path:
                try:
                    self.canv.drawImage(str(stamp_path), 40 * mm, -35 * mm, width=35 * mm, height=35 * mm, mask="auto", preserveAspectRatio=True)
                except Exception:
                    pass
            if sig_path:
                try:
                    self.canv.drawImage(str(sig_path), 8 * mm, -22 * mm, width=30 * mm, height=13 * mm, mask="auto", preserveAspectRatio=True)
                except Exception:
                    pass

    sign_tbl = Table(
        [
            [Paragraph("<b>Исполнитель</b>", st_b), Paragraph("<b>Заказчик</b>", st_b)],
            [
                Paragraph(
                    f"___________________________ / Канунников В.С. /<br/>"
                    f"<font size='7.5' color='#64748B'>М.П. &nbsp; {REPORTING_LANDLORD['short_name']}</font>",
                    st_p,
                ),
                Paragraph(
                    f"<font color='#1D4ED8'><b>✓ ПОДПИСАНО ПЭП (ФЗ-63)</b></font><br/>"
                    f"<font size='7.8' color='#334155'>"
                    f"{guest_name}"
                    + (f" · тел. {guest_phone}" if guest_phone else "")
                    + f"<br/>Дата/время: {(data.get('signed_at') or '').strip() or ci_dt.strftime('%d.%m.%Y')}"
                    f"</font>",
                    st_p,
                ),
            ],
        ],
        colWidths=[92 * mm, 88 * mm],
    )
    sign_tbl.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("TOPPADDING", (0, 0), (1, 0), 0),
        ("BOTTOMPADDING", (0, 0), (1, 0), 28),
        ("LEFTPADDING", (0, 0), (-1, -1), 0),
    ]))
    story.append(_ActStamp())
    story.append(sign_tbl)

    doc.build(story)
    return out_path


def build_reporting_certificate_pdf(data: Dict[str, Any], out_path: Path) -> Path:
    """1-страничная Справка о проживании (логотип iГости, исправлено 'Ибрагимова', печать и подпись)."""
    font_reg, font_bold = register_cyrillic_fonts()
    out_path.parent.mkdir(parents=True, exist_ok=True)

    apt_id = str(data.get("apt_id", "1"))
    apt = APARTMENTS.get(apt_id, {})
    meta = REPORTING_APT_META.get(apt_id, {})
    address = meta.get("short_address") or apt.get("address", "г. Уфа")
    rooms_label = meta.get("rooms_prep", "апартаментах")
    ci_dt = _parse_ru_date(data.get("checkin_date", "")) or datetime.now(UFA_TZ)
    co_dt = _parse_ru_date(data.get("checkout_date", "")) or datetime.now(UFA_TZ)

    total_rub = float(data.get("reporting_total_rub") or data.get("total_rub") or 0)
    nights, per_night = calc_nights_and_rate(data.get("checkin_date", ""), data.get("checkout_date", ""), total_rub)
    guest_name = (data.get("full_name") or "—").strip()

    doc = SimpleDocTemplate(
        str(out_path),
        pagesize=A4,
        leftMargin=20 * mm,
        rightMargin=20 * mm,
        topMargin=18 * mm,
        bottomMargin=18 * mm,
    )
    styles = getSampleStyleSheet()
    st_hdr = ParagraphStyle("CertHdr", parent=styles["Normal"], fontName=font_reg, fontSize=8.8, leading=12, alignment=2, textColor=colors.HexColor("#334155"))
    st_title = ParagraphStyle("CertTitle", parent=styles["Normal"], fontName=font_bold, fontSize=18, leading=22, alignment=TA_CENTER, spaceBefore=22, spaceAfter=18, textColor=colors.HexColor("#0F172A"))
    st_body = ParagraphStyle("CertBody", parent=styles["Normal"], fontName=font_reg, fontSize=11.0, leading=17, spaceAfter=10, textColor=colors.HexColor("#1E293B"))
    st_note = ParagraphStyle("CertNote", parent=styles["Normal"], fontName=font_reg, fontSize=10.5, leading=15, spaceBefore=8, spaceAfter=16, textColor=colors.HexColor("#334155"))
    st_foot = ParagraphStyle("CertFoot", parent=styles["Normal"], fontName=font_reg, fontSize=10.5, leading=15, textColor=colors.HexColor("#0F172A"))

    logo_path = _find_reporting_asset("logo_igosti.png")
    if logo_path:
        logo_cell = RLImage(str(logo_path), width=42 * mm, height=20 * mm, kind="proportional")
    else:
        logo_cell = Paragraph("<font size='16' color='#1D8A99'><b>iГости</b></font><br/><font size='8' color='#64748B'>Аренда квартир Уфа</font>", st_body)

    hdr_text = (
        f"<b>{REPORTING_LANDLORD['short_name']}</b><br/>"
        f"{REPORTING_LANDLORD['address']}<br/>"
        f"Тел.: {REPORTING_LANDLORD['phone']}<br/>"
        f"E-mail: {REPORTING_LANDLORD['email']}<br/>"
        f"Сайт: {REPORTING_LANDLORD['site']}"
    )
    hdr_tbl = Table([[logo_cell, Paragraph(hdr_text, st_hdr)]], colWidths=[65 * mm, 105 * mm])
    hdr_tbl.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
        ("LEFTPADDING", (0, 0), (-1, -1), 0),
        ("RIGHTPADDING", (0, 0), (-1, -1), 0),
    ]))

    accent = Table([[""]], colWidths=[170 * mm], rowHeights=[2.2])
    accent.setStyle(TableStyle([("BACKGROUND", (0, 0), (-1, -1), colors.HexColor("#1D8A99"))]))

    story = [
        hdr_tbl,
        Spacer(1, 6),
        accent,
        Paragraph("СПРАВКА", st_title),
        Paragraph(
            f"Настоящим подтверждается, что <b>{guest_name}</b> действительно "
            f"проживал(-а) в период с <b>{ci_dt.strftime('%d.%m.%Y')}</b> по <b>{co_dt.strftime('%d.%m.%Y')}</b> "
            f"({nights} сут.) в {rooms_label} по адресу: <b>{address}</b>.",
            st_body,
        ),
        Paragraph(
            f"Стоимость проживания составила <b>{format_rub(per_night)} руб. за сутки</b>.<br/>"
            f"Общая стоимость проживания за весь период составила "
            f"<b>{format_rub(total_rub)} руб. ({rubles_to_words(int(round(total_rub)))})</b>.<br/>"
            "Питание в апартаментах не предоставляется и не входит в стоимость аренды.",
            st_body,
        ),
        Paragraph("Справка дана по месту требования.", st_note),
        Paragraph(f"Дата выдачи: {co_dt.strftime('%d.%m.%Y')} г.", st_note),
        Spacer(1, 18),
    ]

    from reportlab.platypus import Flowable
    class _CertStamp(Flowable):
        def __init__(self):
            super().__init__()
            self.width = 0
            self.height = 0
        def draw(self):
            stamp_path = _find_reporting_asset("stamp.png")
            sig_path = _find_reporting_asset("signature.png")
            if stamp_path:
                try:
                    self.canv.drawImage(str(stamp_path), 118 * mm, -34 * mm, width=38 * mm, height=38 * mm, mask="auto", preserveAspectRatio=True)
                except Exception:
                    pass
            if sig_path:
                try:
                    self.canv.drawImage(str(sig_path), 84 * mm, -6.5 * mm, width=32 * mm, height=13 * mm, mask="auto", preserveAspectRatio=True)
                except Exception:
                    pass

    foot_tbl = Table(
        [[
            Paragraph("Управляющий апартаментами «iГости»", st_foot),
            Paragraph("___________________ / Канунников В.С. /", st_foot),
        ]],
        colWidths=[82 * mm, 88 * mm],
    )
    foot_tbl.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "BOTTOM"),
        ("LEFTPADDING", (0, 0), (-1, -1), 0),
        ("RIGHTPADDING", (0, 0), (-1, -1), 0),
    ]))
    story.append(_CertStamp())
    story.append(foot_tbl)

    doc.build(story)
    return out_path


def generate_reporting_bundle(data: Dict[str, Any], tag: str = "guest") -> Dict[str, Any]:
    """Генерирует все 3 PDF отчётных документов и возвращает пути + расчёты."""
    total_rub = float(data.get("reporting_total_rub") or data.get("total_rub") or 0)
    nights, per_night = calc_nights_and_rate(data.get("checkin_date", ""), data.get("checkout_date", ""), total_rub)
    payload = dict(data)
    payload["reporting_total_rub"] = total_rub
    payload["reporting_nights"] = nights
    payload["reporting_per_night"] = per_night

    safe_name = re.sub(r"[^a-zA-Zа-яА-Я0-9_-]+", "_", (data.get("full_name") or tag).strip())[:40]
    ts = datetime.now(UFA_TZ).strftime("%Y%m%d_%H%M%S")
    doc_dir = OUTPUT_DIR / "reporting_docs"
    doc_dir.mkdir(parents=True, exist_ok=True)

    contract_path = doc_dir / f"Dogovor_{safe_name}_{ts}.pdf"
    act_path = doc_dir / f"Act_{safe_name}_{ts}.pdf"
    cert_path = doc_dir / f"Spravka_{safe_name}_{ts}.pdf"

    build_reporting_contract_pdf(payload, contract_path)
    build_reporting_act_pdf(payload, act_path)
    build_reporting_certificate_pdf(payload, cert_path)

    return {
        "contract_path": contract_path,
        "act_path": act_path,
        "cert_path": cert_path,
        "nights": nights,
        "per_night": per_night,
        "total_rub": total_rub,
    }


def _sample_reporting_data(apt_id: str = "3") -> Dict[str, Any]:
    """Тестовые данные для команды /testdocs (поддерживает выбор квартиры 1..5)."""
    aid = str(apt_id) if str(apt_id) in APARTMENTS else "3"
    return {
        "apt_id": aid,
        "full_name": "Симоненко Дмитрий Алексеевич",
        "passport": "8012 345678",
        "phone": "+7 (999) 123-45-67",
        "email": "test@igosti.ru",
        "checkin_date": "20.09.2026",
        "checkout_date": "25.09.2026",
        "signed_at": "20.09.2026 14:23:15",
        "reporting_total_rub": 28500,
    }

def send_reporting_docs_bundle(bot: MaxBotClient, target_user_id: int, data: Dict[str, Any], header_text: str = "") -> Dict[str, Any]:
    """Генерирует и отправляет все 3 PDF (Договор, Акт, Справка) указанному пользователю MAX."""
    bundle = generate_reporting_bundle(data, tag=str(target_user_id))
    ci = data.get("checkin_date", "")
    co = data.get("checkout_date", "")
    intro = header_text or (
        "📑 Ваши отчётные документы за проживание готовы!\n"
        f"Период: {ci} — {co} ({bundle['nights']} сут.)\n"
        f"Стоимость: {format_rub(bundle['total_rub'], False)} ₽ ({format_rub(bundle['per_night'])} ₽/сут.)\n\n"
        "Направляем 3 файла: Договор, Акт выполненных работ и Справку о проживании."
    )
    bot.send_message(user_id=target_user_id, text=intro)
    bot.send_pdf_with_retry(user_id=target_user_id, text="1/3. Договор краткосрочной аренды", file_path=bundle["contract_path"])
    bot.send_pdf_with_retry(user_id=target_user_id, text="2/3. Акт выполненных работ", file_path=bundle["act_path"])
    bot.send_pdf_with_retry(user_id=target_user_id, text="3/3. Справка о проживании", file_path=bundle["cert_path"])
    return bundle


def _send_trash_video_reminder(bot: MaxBotClient, guest_id: int, apt_id: str, caption_text: str) -> None:
    """Отправляет видео расположения мусорных контейнеров (если загружено) для квартиры."""
    grp = TRASH_GROUP_BY_APT.get(apt_id, "")
    trash_tok = load_trash_videos().get(grp, "")
    if trash_tok:
        try:
            bot.send_message(
                user_id=guest_id,
                text=caption_text,
                file_token=trash_tok,
                media_type="video",
            )
            return
        except Exception as exc:
            logger.warning("Не удалось отправить видео мусорных контейнеров %s: %s", guest_id, exc)
    bot.send_message(user_id=guest_id, text=caption_text)


def _get_late_checkout_cutoff(apt_id: str) -> tuple[str, str]:
    """Возвращает (стандартное время выезда, граница полусуток): 12:00->15:00, 13:00->16:00."""
    _, co_t = get_apt_times(apt_id)
    try:
        co_h, co_m = map(int, co_t.split(":"))
    except Exception:
        co_h, co_m = 12, 0
    half_h = (co_h + 3) % 24
    return co_t, f"{half_h:02d}:{co_m:02d}"


def _send_test_eve_reminder(bot: Any, target_user_id: int, apt_id: str) -> None:
    """Тестовая отправка админу точного вечернего напоминания (видео мусорки + кнопки выезда/продления)."""
    apt_title_t = APARTMENTS.get(apt_id, {}).get("title", apt_id)
    co_t, half_t = _get_late_checkout_cutoff(apt_id)
    _send_trash_video_reminder(
        bot,
        target_user_id,
        apt_id,
        "🗑 Видео: где находятся мусорные контейнеры (если планируете ранний выезд — можно вынести с вечера или по пути утром).",
    )
    bot.send_message(
        user_id=target_user_id,
        text=(
            f"Добрый вечер, Дмитрий Алексеевич! Напоминаем, что завтра выезд из «{apt_title_t}» до {co_t}.\n\n"
            f"Подскажите, пожалуйста, ваши планы на завтра 👇\n"
            f"• Поздний выезд до {half_t} — оплата как за полсуток\n"
            f"• Поздний выезд после {half_t} — оплата как за сутки"
        ),
        buttons=[
            [{"type": "callback", "text": f"✅ Выеду по правилам до {co_t}", "payload": f"guest:co_plan:ontime:{apt_id}"}],
            [{"type": "callback", "text": f"⏰ Поздний выезд до {half_t} (½ сут.)", "payload": f"guest:co_plan:half:{apt_id}"}],
            [{"type": "callback", "text": f"🌙 Поздний выезд после {half_t} (1 сут.)", "payload": f"guest:co_plan:full:{apt_id}"}],
            [{"type": "callback", "text": "➕ Продлить проживание на сутки+", "payload": f"guest:co_plan:extend:{apt_id}"}],
        ],
    )


def checkout_reminder_loop(bot: MaxBotClient) -> None:
    """Фоновый поток: в день выезда шлёт напоминание с кнопкой «Я выехал» (10:30) и контроль (12:05) по Уфе."""
    try:
        rem_h, rem_m = map(int, CHECKOUT_REMINDER_TIME.split(":"))
    except Exception:
        rem_h, rem_m = 10, 30

    while True:
        time.sleep(60)
        try:
            now_ufa = datetime.now(UFA_TZ)
            today_str = now_ufa.strftime("%d.%m.%Y")
            now_minutes = now_ufa.hour * 60 + now_ufa.minute
            rem_minutes = rem_h * 60 + rem_m
            late_minutes = 12 * 60 + 5  # 12:05

            bookings = load_bookings()
            changed = False
            now_ts = time.time()
            run_daily_ttlock_cleanup_if_due(bot, now_ufa)
            for guest_id_str, rec in list(bookings.items()):
                if not guest_id_str.isdigit():
                    continue
                if (
                    rec.get("reporting_docs_enabled")
                    and not rec.get("reporting_sent")
                    and rec.get("reporting_due_ts")
                    and now_ts >= float(rec["reporting_due_ts"])
                ):
                    try:
                        b_res = send_reporting_docs_bundle(bot, int(guest_id_str), rec)
                        rec["reporting_sent"] = True
                        rec["reporting_sent_at"] = now_ufa.strftime("%d.%m.%Y %H:%M")
                        changed = True
                        if ADMIN_USER_ID.isdigit():
                            bot.send_message(
                                user_id=int(ADMIN_USER_ID),
                                text=(
                                    f"📑 Отчётные документы автоматически отправлены гостю!\n"
                                    f"• Гость: {rec.get('full_name', guest_id_str)}\n"
                                    f"• {b_res['nights']} сут. × {format_rub(b_res['per_night'])} ₽ = {format_rub(b_res['total_rub'], False)} ₽"
                                ),
                            )
                    except Exception as exc:
                        logger.warning("Не удалось отправить отчётные документы гостю %s: %s", guest_id_str, exc)
                if rec.get("checked_out"):
                    due_ts = rec.get("review_due_ts")
                    if due_ts and not rec.get("review_sent") and now_ts >= float(due_ts):
                        guest_id = int(guest_id_str)
                        apt_id = rec.get("apt_id", "")
                        apt_title = APARTMENTS.get(apt_id, {}).get("title", "квартиры")
                        greeting = extract_greeting_name(rec.get("full_name", ""))
                        try:
                            bot.send_message(
                                user_id=guest_id,
                                text=(
                                    f"{greeting}, спасибо, что выбрали iГости! 🙏\n"
                                    f"Будем очень благодарны, если оцените ваше проживание в «{apt_title}» от 1 до 5:"
                                ),
                                buttons=[
                                    [
                                        {"type": "callback", "text": "1", "payload": f"review:rate:{apt_id}:1"},
                                        {"type": "callback", "text": "2", "payload": f"review:rate:{apt_id}:2"},
                                        {"type": "callback", "text": "3", "payload": f"review:rate:{apt_id}:3"},
                                        {"type": "callback", "text": "4", "payload": f"review:rate:{apt_id}:4"},
                                        {"type": "callback", "text": "5 ⭐", "payload": f"review:rate:{apt_id}:5"},
                                    ]
                                ],
                            )
                            rec["review_sent"] = True
                            changed = True
                        except Exception as exc:
                            logger.warning("Не удалось отправить запрос оценки гостю %s: %s", guest_id, exc)
                    continue
                # Напоминание о мусорных контейнерах + продление / поздний выезд накануне выезда (в 19:00 по Уфе)
                ci_dt_r = _parse_ru_date(rec.get("checkin_date", ""))
                co_dt_r = _parse_ru_date(rec.get("checkout_date", ""))
                today_date_r = now_ufa.date()
                if co_dt_r and now_minutes >= 19 * 60:
                    eve_date_r = co_dt_r.date() - timedelta(days=1)
                    apt_id_r = rec.get("apt_id", "")
                    apt_title_r = APARTMENTS.get(apt_id_r, {}).get("title", "квартиры")
                    greeting_r = extract_greeting_name(rec.get("full_name", ""))
                    gid_r = int(guest_id_str)
                    # 1) Накануне выезда (работает для ВСЕХ броней — включая ранний выезд в 5 утра!)
                    if today_date_r == eve_date_r and not rec.get("eve_reminder_sent"):
                        co_t_r, half_t_r = _get_late_checkout_cutoff(apt_id_r)
                        try:
                            _send_trash_video_reminder(
                                bot,
                                gid_r,
                                apt_id_r,
                                "🗑 Видео: где находятся мусорные контейнеры (если планируете ранний выезд — можно вынести с вечера или по пути утром).",
                            )
                            bot.send_message(
                                user_id=gid_r,
                                text=(
                                    f"Добрый вечер, {greeting_r}! Напоминаем, что завтра выезд из «{apt_title_r}» до {co_t_r}.\n\n"
                                    f"Подскажите, пожалуйста, ваши планы на завтра 👇\n"
                                    f"• Поздний выезд до {half_t_r} — оплата как за полсуток\n"
                                    f"• Поздний выезд после {half_t_r} — оплата как за сутки"
                                ),
                                buttons=[
                                    [{"type": "callback", "text": f"✅ Выеду по правилам до {co_t_r}", "payload": f"guest:co_plan:ontime:{apt_id_r}"}],
                                    [{"type": "callback", "text": f"⏰ Поздний выезд до {half_t_r} (½ сут.)", "payload": f"guest:co_plan:half:{apt_id_r}"}],
                                    [{"type": "callback", "text": f"🌙 Поздний выезд после {half_t_r} (1 сут.)", "payload": f"guest:co_plan:full:{apt_id_r}"}],
                                    [{"type": "callback", "text": "➕ Продлить проживание на сутки+", "payload": f"guest:co_plan:extend:{apt_id_r}"}],
                                ],
                            )
                            rec["eve_reminder_sent"] = True
                            rec["trash_mid_sent"] = True
                            changed = True
                        except Exception as exc:
                            logger.warning("Не удалось отправить вечернее напоминание гостю %s: %s", gid_r, exc)
                    # 2) Доп. напоминание о мусоре на 2-й день (если заезд от 2+ суток и это не тот же вечер, что накануне выезда)
                    elif ci_dt_r and (co_dt_r.date() - ci_dt_r.date()).days >= 2:
                        day2_date_r = ci_dt_r.date() + timedelta(days=1)
                        if today_date_r == day2_date_r and day2_date_r < eve_date_r and not rec.get("trash_mid_sent"):
                            try:
                                _send_trash_video_reminder(
                                    bot,
                                    gid_r,
                                    apt_id_r,
                                    f"Добрый вечер, {greeting_r}! На всякий случай оставляем видео, где находятся мусорные контейнеры для «{apt_title_r}» — удобно, если понадобится вынести мусор во время проживания 🙂",
                                )
                                rec["trash_mid_sent"] = True
                                changed = True
                            except Exception as exc:
                                logger.warning("Не удалось отправить доп. напоминание о мусоре %s: %s", gid_r, exc)

                if rec.get("checkout_date") != today_str:
                    continue
                guest_id = int(guest_id_str)
                apt_id = rec.get("apt_id", "")
                apt_title = APARTMENTS.get(apt_id, {}).get("title", "квартиры")
                greeting = extract_greeting_name(rec.get("full_name", ""))
                _, co_time = get_apt_times(apt_id)
                co_h, co_m = map(int, co_time.split(":"))
                apt_late_minutes = co_h * 60 + co_m + 5
                apt_late_str = f"{apt_late_minutes // 60:02d}:{apt_late_minutes % 60:02d}"
                apt_rem_minutes = max(0, co_h * 60 + co_m - 90)  # 10:30 для выезда 12:00, 11:30 для выезда 13:00
                magnets_note = " и не забудьте оставить магниты в квартире" if apt_id == "3" else ""

                if not rec.get("reminded_morning") and apt_rem_minutes <= now_minutes < apt_late_minutes:
                    try:
                        bot.send_message(
                            user_id=guest_id,
                            text=(
                                f"Доброе утро, {greeting}! Напоминаем, что выезд из «{apt_title}» сегодня до {co_time}.\n"
                                f"Пожалуйста, проверьте личные вещи, вынесите мусор{magnets_note} и закройте дверь.\n\n"
                                "🔐 Как только освободите квартиру — нажмите кнопку «✅ Я выехал» ниже: "
                                "это сразу запустит проверку номера и ускорит возврат вашего залога!"
                            ),
                            buttons=[
                                [{"type": "callback", "text": "✅ Я выехал", "payload": f"guest:checkout:{apt_id}"}],
                                [{"type": "callback", "text": "⏰ Задерживаюсь / продлить", "payload": f"guest:late_checkout:{apt_id}"}],
                            ],
                        )
                        rec["reminded_morning"] = True
                        changed = True
                    except Exception as exc:
                        logger.warning("Не удалось отправить утреннее напоминание гостю %s: %s", guest_id, exc)

                elif not rec.get("reminded_late") and now_minutes >= apt_late_minutes:
                    try:
                        bot.send_message(
                            user_id=guest_id,
                            text=(
                                f"{greeting}, подскажите, пожалуйста, вы уже выехали из «{apt_title}»?\n"
                                "Нажмите кнопку «✅ Я выехал» — мы сразу запустим проверку и возврат залога!"
                            ),
                            buttons=[
                                [{"type": "callback", "text": "✅ Я выехал", "payload": f"guest:checkout:{apt_id}"}],
                                [{"type": "callback", "text": "⏰ Задерживаюсь / продлить", "payload": f"guest:late_checkout:{apt_id}"}],
                            ],
                        )
                        if ADMIN_USER_ID.isdigit():
                            bot.send_message(
                                user_id=int(ADMIN_USER_ID),
                                text=(
                                    f"⚠️ Гость ещё не нажал «Я выехал» (после {apt_late_str}):\n"
                                    f"• Квартира: {apt_title}\n"
                                    f"• Гость: {rec.get('full_name', '')}\n"
                                    f"• Телефон: {rec.get('phone', '—')}"
                                ),
                                buttons=[
                                    [{"type": "callback", "text": "Отправить уведомление гостю", "payload": f"admin:remind_checkout:{guest_id}:{apt_id}"}],
                                    [{"type": "callback", "text": "Гость выехал раньше", "payload": f"admin:early_checkout:{guest_id}:{apt_id}"}],
                                ],
                            )
                        rec["reminded_late"] = True
                        changed = True
                    except Exception as exc:
                        logger.warning("Не удалось отправить контроль выезда гостю %s: %s", guest_id, exc)

            if changed:
                save_bookings(bookings)
        except Exception as exc:
            logger.warning("Ошибка в checkout_reminder_loop: %s", exc)


def main() -> None:
    if not BOT_TOKEN or BOT_TOKEN.startswith("ВСТАВЬТЕ_"):
        raise SystemExit("Укажите токен бота в переменной BOT_TOKEN или в MAX_BOT_TOKEN.")

    bot = MaxBotClient(BOT_TOKEN)
    marker: Optional[int] = None
    threading.Thread(target=checkout_reminder_loop, args=(bot,), daemon=True).start()
    threading.Thread(target=ttlock_unlock_watcher_loop, args=(bot,), daemon=True).start()
    logger.info("Бот запущен (Long Polling + напоминания о выезде). Ожидание сообщений...")

    while True:
        try:
            data = bot.get_updates(marker=marker, timeout=30)
            for upd in data.get("updates", []):
                try:
                    handle_update(bot, upd)
                except Exception as exc:
                    logger.exception("Ошибка при обработке события: %s", exc)
            if data.get("marker") is not None:
                marker = data["marker"]
        except requests.RequestException as exc:
            logger.warning("Сетевая ошибка при опросе MAX API: %s. Пауза 5 с...", exc)
            time.sleep(5)
        except KeyboardInterrupt:
            logger.info("Остановка бота.")
            break


if __name__ == "__main__":
    main()