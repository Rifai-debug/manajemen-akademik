"""
STUDENT GRADE MANAGEMENT SYSTEM
Aplikasi desktop manajemen nilai mahasiswa (tanpa database).

Instalasi (Terminal VS Code):
    python -m pip install customtkinter matplotlib pillow

Menjalankan:
    python student_grade_app.py

Akun:
    Saat pertama dibuka, klik "Buat Akun Baru" dengan nama, NIM, dan kata sandi. Login dan
    logout memakai ketiganya. Kata sandi disimpan dalam bentuk hash di "akun.json" dan
    tiap akun punya file data sendiri (data_<NIM>.json).
    File data tidak dienkripsi: login membatasi akses lewat aplikasi saja.

Penyimpanan:
    Data disimpan di memori dan disalin ke file JSON tiap akun, di folder yang sama.
    Ubah SIMPAN_KE_FILE menjadi False bila data hanya ingin ada selama aplikasi terbuka.
"""

import copy
import hashlib
import hmac
import json
import math
import os
import re
import sys
import threading
import time
import tkinter as tk
import uuid
from datetime import datetime
from pathlib import Path
from tkinter import TclError, filedialog, font as tkfont, messagebox, ttk

import customtkinter as ctk
import numpy as np
import matplotlib
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
from matplotlib.figure import Figure
from PIL import Image, ImageDraw, ImageFilter, ImageTk

matplotlib.use("TkAgg")


def apply_theme():
    """Samakan warna bawaan komponen CustomTkinter dengan tema."""
    theme = ctk.ThemeManager.theme
    overrides = {
        "CTkCheckBox": {"fg_color": PRIMARY, "hover_color": PRIMARY_HOVER,
                        "border_color": MUTED},
        "CTkProgressBar": {"fg_color": NEUTRAL},
        "CTkScrollbar": {"button_color": NEUTRAL_HOVER, "button_hover_color": MUTED},
        "DropdownMenu": {"fg_color": CARD, "hover_color": NEUTRAL_HOVER, "text_color": TEXT},
    }
    for widget, values in overrides.items():
        for key, value in values.items():
            theme[widget][key] = list(value) if isinstance(value, tuple) else value

# ============================================================
# KONFIGURASI
# ============================================================
APP_NAME = "STUDENT GRADE MANAGEMENT SYSTEM"
SIMPAN_KE_FILE = True
DATA_FILE = Path(__file__).resolve().with_name("data_nilai.json")

# Tema Dark Navy + Glassmorphism + Electric Blue + Soft Violet
# Warna berpasangan: (Light Mode, Dark Mode)
BG = ("#EEF2FF", "#0A1128")
BG_SCROLLED = ("#F3EBFF", "#1B1448")    # warna latar di ujung bawah halaman
SIDEBAR = ("#FFFFFF", "#070D20")
CARD = ("#FFFFFF", "#131C3B")
INPUT = ("#F6F8FF", "#0D1530")
BORDER = ("#D5DCF0", "#2A3763")
TEXT = ("#101828", "#F4F6FF")
MUTED = ("#556080", "#9AA6C9")
NEUTRAL = ("#E3E8F8", "#1F2A55")        # tombol sekunder, menu pilihan
NEUTRAL_HOVER = ("#D3DAF2", "#2D3C74")
PRIMARY = "#2F6BFF"                     # electric blue
PRIMARY_HOVER = "#5C8BFF"
SECONDARY = "#9F85F7"                   # soft violet
VIOLET = "#B7A2FF"
SUCCESS = "#2FCB8E"
WARNING = "#F5A524"
DANGER = "#EF5260"
DANGER_HOVER = "#FF7480"
GRADIENT = (PRIMARY, SECONDARY, VIOLET)
WHITE_BG = "#F8FAFF"                    # latar halaman putih premium
WHITE_SCROLLED = "#F2EDFF"

COMPONENTS = [("uts", "UTS"), ("uas", "UAS"), ("final", "Nilai Akhir")]
LETTERS = ["A", "A-", "B+", "B", "B-", "C+", "C", "D", "E"]

DEFAULT_SETTINGS = {
    # huruf: [batas nilai minimum, bobot IPK]
    "scale": {"A": [85, 4.0], "A-": [80, 3.75], "B+": [75, 3.5], "B": [70, 3.0],
              "B-": [65, 2.75], "C+": [60, 2.5], "C": [55, 2.0], "D": [40, 1.0],
              "E": [0, 0.0]},
    "pass_score": 55.0,
    "target_ips": 3.50,
    "theme": "Dark",
}

COMBINED = "Semester Gabungan"
TABLE_COLUMNS = ["No", "Nama Mata Kuliah", "SKS", "UTS", "UAS", "Nilai Akhir",
                 "Nilai Huruf", "Bobot", "Status"]


# ============================================================
# UTILITAS
# ============================================================
def parse_number(text, label, minimum=None, maximum=None):
    """Ubah teks menjadi angka dan validasi rentangnya (koma desimal diterima)."""
    try:
        value = float(str(text).strip().replace(",", "."))
    except ValueError:
        raise ValueError(f"{label} harus berupa angka.") from None
    if not math.isfinite(value):
        raise ValueError(f"{label} harus berupa angka.")
    if minimum is not None and value < minimum:
        raise ValueError(f"{label} tidak boleh kurang dari {minimum:g}.")
    if maximum is not None and value > maximum:
        raise ValueError(f"{label} tidak boleh lebih dari {maximum:g}.")
    return value


def fmt(value, digits=2):
    """Format angka untuk tampilan; '-' bila belum ada."""
    if value is None:
        return "-"
    text = f"{value:.{digits}f}"
    return text.rstrip("0").rstrip(".") if "." in text else text


def period_key(period):
    """Urutan kronologis: tahun akademik, lalu Semester n, lalu Semester Pendek."""
    year, semester = period
    number = re.search(r"\d+", semester)
    if "pendek" in semester.lower():
        order = 1000
    else:
        order = int(number.group()) if number else 999
    return year, order, semester.lower()


def period_label(period):
    return f"{period[0]} | {period[1]}"


# ============================================================
# EFEK VISUAL DAN ANIMASI
# ============================================================
def mode_color(color):
    """Ambil warna sesuai mode tampilan saat ini."""
    if isinstance(color, str):
        return color
    return color[1] if ctk.get_appearance_mode() == "Dark" else color[0]


def resolve(color, light=False):
    """Warna sesuai mode; light=True memaksa varian terang (halaman putih)."""
    if light and not isinstance(color, str):
        return color[0]
    return mode_color(color)


def mix(first, second, amount):
    """Campur dua warna heksadesimal; amount 0..1."""
    a, b = (tuple(int(c[i:i + 2], 16) for i in (1, 3, 5)) for c in (first, second))
    return "#" + "".join(f"{round(x + (y - x) * amount):02x}" for x, y in zip(a, b))


def tween(widget, duration, update, delay=0, done=None):
    """Panggil update(0..1) dengan perlambatan halus; aman bila widget dihancurkan."""
    state = {"job": None}
    root = widget._root()  # jadwal di jendela utama agar aman saat widget dihancurkan

    def start():
        began = time.perf_counter()

        def frame():
            if not widget.winfo_exists():
                return
            progress = min(1.0, (time.perf_counter() - began) / duration)
            update(1 - (1 - progress) ** 3)
            if progress < 1:
                state["job"] = root.after(15, frame)
            elif done:
                done()
        frame()

    def cancel(event=None):
        if state["job"] is not None:
            try:
                root.after_cancel(state["job"])
            except (TclError, ValueError):
                pass
            state["job"] = None

    state["job"] = root.after(delay, start)
    return cancel


def pointer_inside(widget):
    """True bila kursor masih berada di atas widget atau anaknya."""
    try:
        under = widget.winfo_containing(*widget.winfo_pointerxy())
    except (KeyError, TclError):
        return False
    return under is not None and (str(under) + ".").startswith(str(widget) + ".")


class AnimatedButton(ctk.CTkButton):
    """Tombol dengan transisi warna saat disorot dan kilatan saat diklik."""

    def __init__(self, master, **options):
        self.base = options.get("fg_color", PRIMARY)
        self.over = options.pop("hover_color", PRIMARY_HOVER)
        self.level = 0.0
        self.stop_tween = None
        super().__init__(master, hover=False, **options)
        self.bind("<Enter>", lambda _: self.fade_to(1.0), add="+")
        self.bind("<Leave>", self.leave, add="+")
        self.bind("<ButtonPress-1>", self.press, add="+")

    def paint(self):
        if self.level <= 0:
            self.configure(fg_color=self.base)
        else:
            self.configure(fg_color=mix(mode_color(self.base), mode_color(self.over),
                                        self.level))

    def set_base(self, color):
        self.base = color
        self.paint()

    def fade_to(self, target, duration=0.18):
        if self.stop_tween:
            self.stop_tween()
        start = self.level

        def update(t):
            self.level = start + (target - start) * t
            self.paint()
        self.stop_tween = tween(self, duration, update)

    def leave(self, _event=None):
        if not pointer_inside(self):
            self.fade_to(0.0)

    def press(self, _event=None):
        if self.stop_tween:
            self.stop_tween()
        self.configure(fg_color=mix(mode_color(self.over), "#FFFFFF", 0.3))
        self.level = 1.0
        self.stop_tween = tween(self, 0.2, lambda t: self.paint(), delay=90)


def focus_glow(entry):
    """Garis tepi isian menyala saat difokuskan."""
    entry.bind("<FocusIn>", lambda _: entry.configure(border_color=PRIMARY), add="+")
    entry.bind("<FocusOut>", lambda _: entry.configure(border_color=BORDER), add="+")


class SuccessCheck(ctk.CTkFrame):
    """Lingkaran dan centang yang tergambar bertahap."""

    def __init__(self, master, text, font, background=CARD, text_color=TEXT):
        super().__init__(master, fg_color=background, corner_radius=0)
        size = round(110 * self._get_widget_scaling())
        self.size = size
        self.canvas = tk.Canvas(self, width=size, height=size, highlightthickness=0,
                                bg=mode_color(background))
        self.canvas.pack(padx=30, pady=(24, 8))
        ctk.CTkLabel(self, text=text, text_color=text_color, font=font).pack(padx=30,
                                                                       pady=(0, 24))
        self.progress = 0.0
        tween(self.canvas, 0.8, self.draw)

    def draw(self, t):
        self.progress = t
        c, size = self.canvas, self.size
        c.delete("all")
        pad, width = size * 0.08, max(4, size // 18)
        circle = min(1.0, t / 0.6)
        if circle >= 1:
            c.create_oval(pad, pad, size - pad, size - pad, outline=SUCCESS, width=width)
        else:
            c.create_arc(pad, pad, size - pad, size - pad, start=90, extent=-359 * circle,
                         style="arc", outline=SUCCESS, width=width)
        if t > 0.5:
            p = (t - 0.5) / 0.5
            a, b, d = (0.29, 0.52), (0.44, 0.67), (0.72, 0.37)
            first = min(1.0, p / 0.4)
            points = [a, (a[0] + (b[0] - a[0]) * first, a[1] + (b[1] - a[1]) * first)]
            if p > 0.4:
                second = (p - 0.4) / 0.6
                points.append((b[0] + (d[0] - b[0]) * second, b[1] + (d[1] - b[1]) * second))
            c.create_line([v * size for point in points for v in point], fill=SUCCESS,
                          width=width, capstyle="round", joinstyle="round")


class CardBody(ctk.CTkFrame):
    """Isi kartu. Perintah pack/grid diteruskan ke bingkai gradien pembungkusnya."""

    def __init__(self, shell):
        super().__init__(shell, fg_color=CARD, corner_radius=0)
        ctk.CTkFrame.pack(self, fill="both", expand=True, padx=6, pady=6)

    def pack(self, **options):
        if "padx" in options or "pady" in options or "fill" in options or "side" in options:
            self.master.pack(**options)

    def grid(self, **options):
        self.master.grid(**options)

    def grid_remove(self):
        self.master.grid_remove()


class GradientCard(ctk.CTkFrame):
    """Kartu bergaya kaca dengan garis tepi gradien dan sudut membulat."""
    RADIUS = 14

    def __init__(self, master, light=False, lift=False):
        super().__init__(master, fg_color="transparent")
        self.light = light
        self.lift_enabled = lift
        self.raised = 0.0
        self.stop_lift = None
        self.base_pad = None
        self.backdrop = tk.Label(self, borderwidth=0, highlightthickness=0, padx=0, pady=0,
                                 bg=resolve(CARD, light))
        self.backdrop.place(x=0, y=0, relwidth=1, relheight=1)
        self.outside = WHITE_BG if light else mode_color(BG)
        self.masks = None
        self.photo = None
        self.pending = False
        self.body = CardBody(self)
        if light:
            self.body.configure(fg_color=resolve(CARD, True))
        self.backdrop.bind("<Configure>", lambda _: self.schedule())
        self.hover = 0.0
        self.stop_hover = None
        tk.Frame.bind(self, "<Enter>", lambda _: self.glow_to(1.0), add="+")
        tk.Frame.bind(self, "<Leave>", self.unhover, add="+")

    def lift_to(self, target):
        """Kartu terangkat beberapa piksel saat disorot (hover lift)."""
        manager = self.winfo_manager()
        if not self.lift_enabled or manager not in ("grid", "pack"):
            return
        info = self.grid_info() if manager == "grid" else self.pack_info()
        if self.base_pad is None:
            pad = info.get("pady", 0)
            pad = pad if isinstance(pad, (tuple, list)) else (pad, pad)
            self.base_pad = tuple(int(float(str(v))) for v in pad)
        if self.stop_lift:
            self.stop_lift()
        start, base = self.raised, self.base_pad

        def update(t):
            self.raised = start + (target - start) * t
            lift = round(5 * self.raised)
            pad = (max(0, base[0] - lift), base[1] + lift)
            if manager == "grid":
                self.grid_configure(pady=pad)
            else:
                self.pack_configure(pady=pad)
        self.stop_lift = tween(self, 0.18, update)

    def glow_to(self, target):
        """Garis tepi menyala halus saat kartu disorot."""
        self.lift_to(target)
        if target == self.hover:
            return
        if self.stop_hover:
            self.stop_hover()
        start = self.hover

        def update(t):
            self.hover = start + (target - start) * t
            self.render()
        self.stop_hover = tween(self, 0.2, update)

    def unhover(self, _event=None):
        if not pointer_inside(self):
            self.glow_to(0.0)

    def set_outside(self, color):
        if color != self.outside:
            self.outside = color
            self.schedule()

    def schedule(self):
        if not self.pending:
            self.pending = True
            self.backdrop.after_idle(self.render)

    def render(self):
        self.pending = False
        if not self.backdrop.winfo_exists():
            return
        size = self.backdrop.winfo_width(), self.backdrop.winfo_height()
        if min(size) < 8:
            return
        if self.masks is None or self.masks[0].size != size:
            scale = self._get_widget_scaling()
            big = size[0] * 2, size[1] * 2
            masks = []
            for inset in (0, max(2, round(3 * scale))):
                mask = Image.new("L", big, 0)
                ImageDraw.Draw(mask).rounded_rectangle(
                    (inset, inset, big[0] - 1 - inset, big[1] - 1 - inset),
                    radius=max(1, int(self.RADIUS * 2 * scale) - inset), fill=255)
                masks.append(mask.resize(size, Image.LANCZOS))
            self.masks = masks
        stripe = Image.new("RGB", (len(GRADIENT), 1))
        for index, color in enumerate(GRADIENT):
            # tepi dibuat agak tembus pandang agar berkesan kaca
            stripe.putpixel((index, 0), tuple(int(mix(resolve(CARD, self.light), color, 0.6 + 0.4 * self.hover)[i:i + 2], 16)
                                              for i in (1, 3, 5)))
        image = Image.new("RGB", size, self.outside)
        image.paste(stripe.resize(size, Image.BILINEAR), (0, 0), self.masks[0])
        image.paste(Image.new("RGB", size, resolve(CARD, self.light)), (0, 0), self.masks[1])
        self.photo = ImageTk.PhotoImage(image, master=self.backdrop)
        self.backdrop.configure(image=self.photo)


class AnimatedCheckBox(ctk.CTkFrame):
    """Checkbox dengan kotak yang "memantul" dan centang yang tergambar bertahap."""

    def __init__(self, master, text, font, command=None, background=CARD):
        super().__init__(master, fg_color="transparent")
        self.light = isinstance(background, str)   # latar putih: warna terang
        self.command = command
        self.value = 0
        self.progress = 0.0
        self.cancel = None
        self.size = round(26 * self._get_widget_scaling())
        self.canvas = tk.Canvas(self, width=self.size, height=self.size, highlightthickness=0,
                                bg=mode_color(background), cursor="hand2", takefocus=1)
        self.canvas.pack(side="left")
        label = ctk.CTkLabel(self, text=text, text_color=resolve(TEXT, self.light), font=font,
                             cursor="hand2")
        label.pack(side="left", padx=(6, 0))
        self.canvas.bind("<Button-1>", lambda _: self.toggle())
        self.canvas.bind("<space>", lambda _: self.toggle())
        label.bind("<Button-1>", lambda _: self.toggle())
        self.draw()

    def get(self):
        return self.value

    def select(self):
        self.value, self.progress = 1, 1.0
        self.draw()

    def deselect(self):
        self.value, self.progress = 0, 0.0
        self.draw()

    def toggle(self):
        self.value = 1 - self.value
        start, end = self.progress, float(self.value)
        if self.cancel:
            self.cancel()

        def update(t):
            self.progress = start + (end - start) * t
            self.draw()
        self.cancel = tween(self.canvas, 0.28, update, done=self.command)

    def draw(self):
        c, p, size = self.canvas, self.progress, self.size
        c.delete("all")
        half = size * 0.36 * (1 + 0.18 * math.sin(math.pi * p))  # efek memantul
        mid, r = size / 2, size * 0.13
        a, b = mid - half, mid + half
        points = [a + r, a, b - r, a, b, a, b, a + r, b, b - r, b, b, b - r, b, a + r, b,
                  a, b, a, b - r, a, a + r, a, a]
        base = resolve(INPUT, self.light)
        c.create_polygon(points, smooth=True, fill=mix(base, PRIMARY, p), width=2,
                         outline=mix(resolve(MUTED, self.light), SECONDARY, p))
        if p > 0.05:
            tick = [(0.30, 0.52), (0.44, 0.66), (0.72, 0.36)]
            line = [tick[0]]
            first = min(1.0, p / 0.45)
            line.append(tuple(s + (e - s) * first for s, e in zip(tick[0], tick[1])))
            if p > 0.45:
                second = (p - 0.45) / 0.55
                line.append(tuple(s + (e - s) * second for s, e in zip(tick[1], tick[2])))
            c.create_line([v * size for point in line for v in point], fill="#FFFFFF",
                          width=max(2, size // 11), capstyle="round", joinstyle="round")


def roll_number(label, text, duration=0.9):
    """Animasi angka bergulir dari 0 ke nilai akhir."""
    if not re.fullmatch(r"\d+(\.\d+)?", text):
        label.configure(text=text)
        return
    target = float(text)
    digits = len(text.partition(".")[2])
    label.configure(text=f"{0:.{digits}f}")
    tween(label, duration,
          lambda t: label.configure(text=text if t >= 1 else f"{target * t:.{digits}f}"),
          delay=120)


# ============================================================
# DATA MANAGER (pengganti database)
# ============================================================
class DataManager:
    """Menyimpan seluruh data sebagai dictionary Python, dengan salinan file JSON."""

    def __init__(self, path=DATA_FILE, persist=SIMPAN_KE_FILE):
        self.path = Path(path)
        self.persist = persist
        self.load_warning = ""
        self.data = self.empty_data()
        if persist and self.path.exists():
            try:
                self.data = self.read_file(self.path)
                self.keep_old_version()
            except (OSError, ValueError) as error:
                stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
                damaged = self.path.with_name(f"{self.path.stem}_rusak_{stamp}.json")
                self.path.replace(damaged)
                self.load_warning = (f"File data tidak dapat dibaca ({error}).\n"
                                     f"File lama disimpan sebagai {damaged.name}.")

    def keep_old_version(self):
        """Salin file data versi lama sekali saja sebelum formatnya diubah."""
        text = self.path.read_text(encoding="utf-8")
        copy_path = self.path.with_name(f"{self.path.stem}_versi_lama.json")
        if ('"hours"' in text or ('"uts"' in text and '"final"' not in text)) and not copy_path.exists():
            copy_path.write_text(text, encoding="utf-8")

    @staticmethod
    def empty_data():
        return {"student": {}, "courses": [], "periods": [], "activity": [],
                "settings": copy.deepcopy(DEFAULT_SETTINGS)}

    def note(self, text):
        """Catat aktivitas terbaru (dipanggil di dalam commit)."""
        log = self.data.setdefault("activity", [])
        log.append({"t": datetime.now().isoformat(timespec="seconds"), "text": text})
        del log[:-40]

    def read_file(self, path):
        with open(path, "r", encoding="utf-8") as handle:
            raw = json.load(handle)
        if not isinstance(raw, dict) or not {"student", "courses", "settings"} <= raw.keys():
            raise ValueError("format file tidak dikenali")
        data = self.empty_data()
        data["student"] = {k: v for k, v in raw["student"].items()
                           if k in ("year", "semester")}
        data["periods"] = [list(p) for p in raw.get("periods", [])]
        data["activity"] = [a for a in raw.get("activity", [])
                            if isinstance(a, dict) and {"t", "text"} <= a.keys()][-40:]
        old = dict(raw["settings"])
        factor = old.get("sks_per_hour", 1.0)
        data["settings"].update({k: v for k, v in old.items() if k in DEFAULT_SETTINGS})
        for item in raw["courses"]:
            if not {"id", "year", "semester", "name"} <= item.keys() or not (
                    "sks" in item or "hours" in item):
                raise ValueError("data mata kuliah tidak lengkap")
            course = {key: item[key] for key in ("id", "year", "semester", "name")}
            # file versi lama menyimpan jam kuliah, bukan SKS
            course["sks"] = item["sks"] if "sks" in item else max(
                1, int(item["hours"] * factor + 0.5))
            for key, _ in COMPONENTS:
                course[key] = item.get(key)
            # versi lama tidak menyimpan nilai akhir: pertahankan rata-rata UTS dan UAS
            if "final" not in item and None not in (course["uts"], course["uas"]):
                course["final"] = round((course["uts"] + course["uas"]) / 2 + 1e-9, 2)
            data["courses"].append(course)
        return data

    def write_file(self, path):
        temp = Path(str(path) + ".tmp")
        with open(temp, "w", encoding="utf-8") as handle:
            json.dump(self.data, handle, indent=2, ensure_ascii=False)
        os.replace(temp, path)  # penulisan atomik: file lama aman bila gagal

    def commit(self, change):
        """Jalankan perubahan; kembalikan data semula bila gagal (mirip transaksi)."""
        backup = copy.deepcopy(self.data)
        try:
            result = change()
            if self.persist:
                self.write_file(self.path)
            return result
        except Exception:
            self.data = backup
            raise

    def restore(self, path):
        restored = self.read_file(path)
        self.commit(lambda: setattr(self, "data", restored))

    @property
    def settings(self):
        return self.data["settings"]


# ============================================================
# ACCOUNT MANAGER (daftar, login, kata sandi)
# ============================================================
class AccountManager:
    NIM = re.compile(r"^[A-Za-z0-9][A-Za-z0-9.-]{3,19}$")
    MIN_PASSWORD = 6
    ITERATIONS = 200_000

    def __init__(self, folder=DATA_FILE.parent, persist=SIMPAN_KE_FILE):
        self.folder = Path(folder)
        self.persist = persist
        self.path = self.folder / "akun.json"
        self.memory = {}   # akun bila persist=False
        self.stores = {}   # data akun bila persist=False

    def load(self):
        if not self.persist:
            return dict(self.memory)
        if not self.path.exists():
            return {}
        try:
            with open(self.path, "r", encoding="utf-8") as handle:
                users = json.load(handle)
            if not all({"salt", "hash"} <= u.keys() and (
                    {"name", "nim"} <= u.keys() or "username" in u) for u in users.values()):
                raise ValueError
        except (ValueError, AttributeError):
            raise ValueError(f"File akun rusak: {self.path}") from None
        return users

    def save(self, users):
        if not self.persist:
            self.memory = users
            return
        temp = self.path.with_name("akun.json.tmp")
        with open(temp, "w", encoding="utf-8") as handle:
            json.dump(users, handle, indent=2)
        os.replace(temp, self.path)

    def _hash(self, password, salt):
        return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"),
                                   bytes.fromhex(salt), self.ITERATIONS).hex()

    @staticmethod
    def _clean(name):
        return " ".join(str(name).split())

    def _secret(self, password, confirm):
        if len(password) < self.MIN_PASSWORD:
            raise ValueError(f"Kata sandi minimal {self.MIN_PASSWORD} karakter.")
        if password != confirm:
            raise ValueError("Konfirmasi kata sandi tidak sama.")
        salt = os.urandom(16).hex()
        return {"salt": salt, "hash": self._hash(password, salt)}

    def _matches(self, record, password):
        return hmac.compare_digest(self._hash(password, record["salt"]), record["hash"])

    def register(self, name, nim, password, confirm):
        name, nim = self._clean(name), nim.strip()
        if not 2 <= len(name) <= 60:
            raise ValueError("Nama wajib diisi (2-60 karakter).")
        if not self.NIM.match(nim):
            raise ValueError("NIM 4-20 karakter: angka atau huruf (boleh titik dan strip).")
        users = self.load()
        key = nim.lower()
        if "nim" in users.get(key, {}):
            raise ValueError("NIM ini sudah terdaftar.")
        record = {"name": name, "nim": nim, **self._secret(password, confirm)}
        first = not users
        # akun email dari versi sebelumnya dipindahkan bila kata sandinya sama
        legacy = [k for k, u in users.items()
                  if "nim" not in u and self._matches(u, password)]
        source = None
        if len(legacy) == 1:
            source = self.data_path(users.pop(legacy[0])["username"])
        elif first:  # data dari versi tanpa login
            source = self.folder / "data_nilai.json"
        new = self.data_path(nim)
        if self.persist and source and source.exists() and not new.exists():
            new.write_bytes(source.read_bytes())
        users[key] = record
        self.save(users)
        return nim

    def check_identity(self, name, nim):
        """Periksa nama dan NIM pendaftar tanpa membuat akun (langkah 1)."""
        name, nim = self._clean(name), nim.strip()
        if not 2 <= len(name) <= 60:
            raise ValueError("Nama wajib diisi (2-60 karakter).")
        if not self.NIM.match(nim):
            raise ValueError("NIM 4-20 karakter: angka atau huruf (boleh titik dan strip).")
        if "nim" in self.load().get(nim.lower(), {}):
            raise ValueError("NIM ini sudah terdaftar.")

    def login(self, name, nim, password):
        user = self.load().get(nim.strip().lower())
        if (not user or "nim" not in user
                or user["name"].lower() != self._clean(name).lower()
                or not self._matches(user, password)):
            raise ValueError("Nama, NIM, atau kata sandi salah.")
        return user["nim"]

    def name_of(self, nim):
        return self.load()[nim.lower()]["name"]

    def change_password(self, nim, old, new, confirm):
        users = self.load()
        record = users.get(nim.lower())
        if not record or not self._matches(record, old):
            raise ValueError("Kata sandi lama salah.")
        record.update(self._secret(new, confirm))
        self.save(users)

    def data_path(self, username):
        return self.folder / f"data_{username.lower()}.json"

    def open_store(self, username):
        if not self.persist:
            return self.stores.setdefault(
                username.lower(), DataManager(self.data_path(username), False))
        return DataManager(self.data_path(username), True)


# ============================================================
# STUDENT MANAGER
# ============================================================
class StudentManager:
    def __init__(self, store, username=""):
        self.store = store
        self.username = username

    @property
    def profile(self):
        return self.store.data["student"]

    @staticmethod
    def check_period(year, semester):
        match = re.fullmatch(r"(\d{4})/(\d{4})", year)
        if not match or int(match.group(2)) != int(match.group(1)) + 1:
            raise ValueError("Tahun akademik harus berformat 2026/2027.")
        if not semester:
            raise ValueError("Semester wajib diisi.")

    def save(self, year, semester):
        """Tambah semester (bila baru) dan jadikan aktif."""
        year, semester = "".join(year.split()), " ".join(semester.split())
        self.check_period(year, semester)

        def change():
            existing = next((p for p in self.periods()
                             if p[0] == year and p[1].lower() == semester.lower()), None)
            period = existing or (year, semester)
            self.store.data["student"] = {"year": period[0], "semester": period[1]}
            self.add_period(*period)
            self.store.note(f"Semester {period[1]} ({period[0]}) dipilih")
        self.store.commit(change)

    def add_period(self, year, semester):
        if not any(p[0] == year and p[1].lower() == semester.lower()
                   for p in self.store.data["periods"]):
            self.store.data["periods"].append([year, semester])

    def periods(self):
        found = {(p[0], p[1]) for p in self.store.data["periods"]}
        found |= {(c["year"], c["semester"]) for c in self.store.data["courses"]}
        return sorted(found, key=period_key)

    def active_period(self):
        if "year" not in self.profile:
            return None
        return self.profile["year"], self.profile["semester"]

    def set_active_period(self, period):
        def change():
            self.profile["year"], self.profile["semester"] = period
        self.store.commit(change)


# ============================================================
# GRADE MANAGER (seluruh perhitungan akademik)
# ============================================================
class GradeManager:
    def __init__(self, store):
        self.store = store

    def letter(self, score):
        if score is None:
            return "-", None
        for letter in LETTERS:
            minimum, point = self.store.settings["scale"][letter]
            if score >= minimum:
                return letter, point
        return "E", self.store.settings["scale"]["E"][1]

    def status(self, score):
        if score is None:
            return "Belum Lengkap"
        return "Lulus" if score >= self.store.settings["pass_score"] else "Tidak Lulus"

    def evaluate(self, course):
        score = course["final"]
        letter, point = self.letter(score)
        return {**course, "final": score,
                "letter": letter, "point": point, "status": self.status(score)}

    def summary(self, courses):
        rows = [self.evaluate(c) for c in courses]
        graded = [r for r in rows if r["final"] is not None]
        graded_sks = sum(r["sks"] for r in graded)
        return {
            "count": len(rows),
            "sks": sum(r["sks"] for r in rows),
            "graded": len(graded),
            "graded_sks": graded_sks,
            "average": sum(r["final"] for r in graded) / len(graded) if graded else None,
            "ips": sum(r["sks"] * r["point"] for r in graded) / graded_sks
            if graded_sks else None,
            "passed": sum(r["status"] == "Lulus" for r in graded),
            "failed": sum(r["status"] == "Tidak Lulus" for r in graded),
            "best": max(graded, key=lambda r: r["final"]) if graded else None,
            "worst": min(graded, key=lambda r: r["final"]) if graded else None,
        }

    def cumulative(self, groups):
        """IPK berjalan: groups = daftar mata kuliah per semester, urut waktu."""
        taken, result = [], []
        for courses in groups:
            taken += courses
            result.append(self.summary(taken)["ips"])
        return result

    def table_row(self, number, course):
        r = self.evaluate(course)
        return [number, r["name"], r["sks"], r["uts"], r["uas"], r["final"], r["letter"],
                r["point"], r["status"]]

    def indicator(self, ips):
        if ips is None:
            return "Belum ada nilai", MUTED
        if ips >= 3.5:
            return "Sangat Baik", SUCCESS
        if ips >= 3.0:
            return "Baik", SECONDARY
        if ips >= 2.0:
            return "Cukup", WARNING
        return "Perlu Perhatian", DANGER

    def save_settings(self, scale, pass_score, target):
        minimums = [scale[letter][0] for letter in LETTERS]
        if any(a <= b for a, b in zip(minimums, minimums[1:])) or minimums[-1] != 0:
            raise ValueError("Batas nilai harus menurun dari A ke E, dan batas E harus 0.")
        points = [scale[letter][1] for letter in LETTERS]
        if any(a < b for a, b in zip(points, points[1:])):
            raise ValueError("Bobot IPK tidak boleh naik dari A ke E.")

        def change():
            self.store.settings.update(scale=scale, pass_score=pass_score,
                                       target_ips=target)
        self.store.commit(change)


# ============================================================
# COURSE MANAGER
# ============================================================
class CourseManager:
    def __init__(self, store, students):
        self.store = store
        self.students = students

    def all(self, year=None, semester=None, query=""):
        query = query.strip().lower()
        return [c for c in self.store.data["courses"]
                if (year is None or c["year"] == year)
                and (semester is None or c["semester"] == semester)
                and (not query or query in c["name"].lower())]

    def active(self, query=""):
        period = self.students.active_period()
        return self.all(*period, query=query) if period else []

    def get(self, course_id):
        return next((c for c in self.store.data["courses"] if c["id"] == course_id), None)

    def find(self, period, name):
        name = " ".join(str(name).split()).lower()
        return next((c for c in self.all(*period) if c["name"].lower() == name), None)

    def validate(self, period, name, sks, course_id=None):
        name = " ".join(str(name).split())
        if not name:
            raise ValueError("Nama mata kuliah wajib diisi.")
        sks = parse_number(sks, "SKS", 1, 24)
        if not sks.is_integer():
            raise ValueError("SKS harus berupa bilangan bulat.")
        other = self.find(period, name)
        if other and other["id"] != course_id:
            raise ValueError(f"Mata kuliah '{name}' sudah ada pada periode ini.")
        return {"name": name, "sks": int(sks)}

    def _insert(self, period, values):
        course = {"id": uuid.uuid4().hex, "year": period[0], "semester": period[1],
                  **values, **{key: None for key, _ in COMPONENTS}}
        self.store.data["courses"].append(course)
        self.students.add_period(*period)
        return course

    def add(self, name, sks):
        period = self.students.active_period()
        if not period:
            raise ValueError("Tambahkan semester terlebih dahulu.")
        values = self.validate(period, name, sks)
        def change():
            course = self._insert(period, values)
            self.store.note(f"Mata kuliah {values['name']} ditambahkan")
            return course
        return self.store.commit(change)

    def update(self, course_id, name, sks):
        course = self.get(course_id)
        values = self.validate((course["year"], course["semester"]), name, sks, course_id)
        def change():
            self.get(course_id).update(values)
            self.store.note(f"Mata kuliah {values['name']} diperbarui")
        self.store.commit(change)

    def set_grades(self, course_id, grades):
        """Simpan nilai; teks kosong berarti komponen belum dinilai."""
        values = {}
        for key, label in COMPONENTS:
            text = str(grades.get(key, "")).strip()
            values[key] = round(parse_number(text, label, 0, 100), 2) if text else None
        def change():
            course = self.get(course_id)
            course.update(values)
            self.store.note(f"Nilai {course['name']} disimpan")
        self.store.commit(change)

    def delete(self, course_id):
        def change():
            gone = self.get(course_id)
            self.store.data["courses"] = [c for c in self.store.data["courses"]
                                          if c["id"] != course_id]
            if gone:
                self.store.note(f"Mata kuliah {gone['name']} dihapus")
        self.store.commit(change)


# ============================================================
# ZOOM GRAFIK
# ============================================================
class ChartZoom:
    """Perbesar, perkecil, dan geser sumbu mata kuliah dengan animasi halus."""
    DURATION = 0.35  # detik
    MIN_ITEMS = 3

    def __init__(self, figure, axis, canvas, count, vertical):
        self.figure, self.axis, self.canvas = figure, axis, canvas
        self.count, self.vertical = count, vertical
        self.widget = canvas.get_tk_widget()
        self.view = (-0.5, count - 0.5)
        self.target = self.view
        self.job = None
        self.drag_start = None

        self.widget.bind("<Control-MouseWheel>", self.on_wheel)
        self.widget.bind("<Control-Button-4>", self.on_wheel)
        self.widget.bind("<Control-Button-5>", self.on_wheel)
        self.widget.bind("<ButtonPress-1>", self.start_drag, add="+")
        self.widget.bind("<B1-Motion>", self.drag, add="+")
        self.widget.bind("<ButtonRelease-1>", lambda _: self.settle(), add="+")
        self.widget.bind("<Destroy>", lambda _: self.stop(), add="+")
        self.widget.bind("<Double-Button-1>", lambda _: self.reset(), add="+")
        # tata letak dihitung ulang hanya saat ukuran jendela berubah
        canvas.mpl_connect("resize_event",
                           lambda _: figure.set_layout_engine("constrained"))
        self.apply(*self.view)

    def clamp(self, low, high):
        span = min(self.count, max(min(self.MIN_ITEMS, self.count), high - low))
        middle = (low + high) / 2
        low = min(max(middle - span / 2, -0.5), self.count - 0.5 - span)
        return low, low + span

    def apply(self, low, high):
        self.view = (low, high)
        if self.vertical:
            self.axis.set_ylim(high, low)  # nilai tertinggi tetap di atas
            labels = self.axis.get_yticklabels()
        else:
            self.axis.set_xlim(low, high)
            labels = self.axis.get_xticklabels()
        size = max(5.0, min(9.0, 120 / (high - low)))  # huruf menyesuaikan zoom
        for label in labels:
            label.set_fontsize(size)

    def stop(self):
        if self.job is not None:
            self.widget.after_cancel(self.job)
            self.job = None

    def animate_to(self, low, high):
        self.stop()
        self.target = self.clamp(low, high)
        origin, began = self.view, time.perf_counter()
        self.figure.set_layout_engine("none")  # cegah grafik bergoyang

        def step():
            t = min(1.0, (time.perf_counter() - began) / self.DURATION)
            ease = 4 * t ** 3 if t < 0.5 else 1 - (-2 * t + 2) ** 3 / 2
            self.apply(*(a + (b - a) * ease for a, b in zip(origin, self.target)))
            if t < 1:
                self.canvas.draw()
                self.job = self.widget.after(12, step)
            else:
                self.job = None
                self.settle()

        step()

    def settle(self):
        """Rapikan margin agar nama mata kuliah tidak terpotong."""
        self.figure.set_layout_engine("constrained")
        self.canvas.draw()

    def zoom(self, factor, anchor=0.5):
        low, high = self.target
        point = low + (high - low) * anchor
        span = min(self.count, max(self.MIN_ITEMS, (high - low) * factor))
        self.animate_to(point - span * anchor, point + span * (1 - anchor))

    def reset(self):
        self.animate_to(-0.5, self.count - 0.5)

    def on_wheel(self, event):
        zoom_in = event.num == 4 or event.delta > 0
        box = self.axis.bbox
        if self.vertical:  # koordinat Tk dihitung dari atas
            anchor = (event.y - (self.widget.winfo_height() - box.y1)) / box.height
        else:
            anchor = (event.x - box.x0) / box.width
        self.zoom(0.8 if zoom_in else 1.25, min(1.0, max(0.0, anchor)))
        return "break"  # halaman tidak ikut tergulir

    def start_drag(self, event):
        self.stop()
        self.target = self.view
        self.drag_start = (event.x, event.y, self.view)

    def drag(self, event):
        if self.drag_start is None:
            return
        x, y, (low, high) = self.drag_start
        box = self.axis.bbox
        moved = (event.y - y) / box.height if self.vertical else (event.x - x) / box.width
        shift = -moved * (high - low)
        self.target = self.clamp(low + shift, high + shift)
        self.figure.set_layout_engine("none")
        self.apply(*self.target)
        self.canvas.draw_idle()


# ============================================================
# CHART MANAGER
# ============================================================
class ChartManager:
    def __init__(self, family):
        self.family = family
        self.memory = {}   # nilai grafik sebelumnya, untuk transisi perbandingan semester
        self.delay = 200   # jeda (ms) sebelum animasi grafik mulai

    light = False   # True saat halaman putih sedang dibangun

    @staticmethod
    def pick(color):
        if ChartManager.light:
            return color[0]
        return color[1] if ctk.get_appearance_mode() == "Dark" else color[0]

    @staticmethod
    def score_color(score):
        if score >= 85:
            return SUCCESS
        if score >= 70:
            return SECONDARY
        if score >= 55:
            return WARNING
        return DANGER

    def _figure(self, parent, height, title):
        figure = Figure(figsize=(8, height / 100), dpi=100, facecolor=self.pick(CARD),
                        layout="constrained")
        axis = figure.add_subplot(111)
        axis.set_facecolor(self.pick(CARD))
        axis.set_title(title, color=self.pick(TEXT), fontsize=12, loc="left")
        axis.tick_params(colors=self.pick(MUTED), labelsize=9)
        for spine in axis.spines.values():
            spine.set_color(self.pick(BORDER))
        axis.spines[["top", "right"]].set_visible(False)
        return figure, axis

    def _embed(self, parent, figure, height, zoom=None):
        """zoom: (axis, jumlah data, sumbu_vertikal) untuk grafik yang bisa di-zoom."""
        canvas = FigureCanvasTkAgg(figure, master=parent)
        widget = canvas.get_tk_widget()
        widget.configure(height=height, highlightthickness=0, bg=self.pick(CARD))
        widget.pack(fill="both", expand=True, padx=10, pady=10)
        if zoom and zoom[1] > ChartZoom.MIN_ITEMS - 1:
            axis, count, vertical = zoom
            figure.zoomer = ChartZoom(figure, axis, canvas, count, vertical)
        canvas.draw_idle()
        return figure

    @staticmethod
    def _short(name, limit):
        name = name.replace("$", "\\$")
        return "\n".join(line if len(line) <= limit else line[:limit - 1] + "…"
                         for line in name.split("\n"))

    @staticmethod
    def smooth(values, per=14):
        """Kurva mulus (kubik monoton) yang melewati semua titik tanpa melonjak."""
        y = np.asarray(values, dtype=float)
        n = len(y)
        if n < 3:
            xs = np.linspace(0, n - 1, max(2, (n - 1) * per + 1)) if n > 1 else np.array([0.0])
            return xs, np.interp(xs, np.arange(n), y) if n > 1 else y
        slope = np.diff(y)
        m = np.zeros(n)
        m[0], m[-1] = slope[0], slope[-1]
        for i in range(1, n - 1):
            if slope[i - 1] * slope[i] > 0:
                m[i] = 2 / (1 / slope[i - 1] + 1 / slope[i])
        xs = np.linspace(0, n - 1, (n - 1) * per + 1)
        i = np.minimum(xs.astype(int), n - 2)
        t = xs - i
        ys = ((2 * t ** 3 - 3 * t ** 2 + 1) * y[i] + (t ** 3 - 2 * t ** 2 + t) * m[i]
              + (-2 * t ** 3 + 3 * t ** 2) * y[i + 1] + (t ** 3 - t ** 2) * m[i + 1])
        return xs, ys

    def backdrop(self, axis):
        """Latar grafik: gradien lembut dari kartu ke sedikit warna biru di bawah."""
        card = self.pick(CARD)
        low = mix(card, PRIMARY, 0.10 if ChartManager.light else 0.16)
        top = [int(card[i:i + 2], 16) / 255 for i in (1, 3, 5)]
        bottom = [int(low[i:i + 2], 16) / 255 for i in (1, 3, 5)]
        ramp = np.linspace(0, 1, 64)[:, None, None]
        image = np.array(bottom) * (1 - ramp) + np.array(top) * ramp
        axis.imshow(image, extent=(0, 1, 0, 1), transform=axis.transAxes, aspect="auto",
                    zorder=-5, origin="lower", interpolation="bilinear")

    def soft_grid(self, axis, which="both"):
        axis.grid(True, axis=which, color=self.pick(BORDER), linestyle=(0, (1, 3)),
                  linewidth=1.0, alpha=0.8)
        axis.set_axisbelow(True)

    def tooltip(self, figure, axis, targets):
        """Tooltip yang muncul memudar dan naik halus. targets: [(fungsi_hit, (x, y), teks)]."""
        canvas = figure.canvas
        widget = canvas.get_tk_widget()
        box = axis.annotate("", xy=(0, 0), xytext=(0, 10), textcoords="offset points",
                            ha="center", va="bottom", fontsize=9, fontweight="bold",
                            color="#FFFFFF", zorder=20, annotation_clip=False,
                            bbox={"boxstyle": "round,pad=0.5", "fc": mix(PRIMARY, "#1B1448", 0.35),
                                  "ec": VIOLET, "lw": 1})
        box.set_in_layout(False)
        box.set_visible(False)
        state = {"now": None, "stop": None}

        def paint(alpha, rise):
            box.set_alpha(alpha)
            box.get_bbox_patch().set_alpha(alpha)
            box.set_position((0, 4 + 8 * rise))
            canvas.draw_idle()

        def show(target):
            if state["stop"]:
                state["stop"]()
            if target is None:
                state["now"] = None
                if box.get_visible():
                    state["stop"] = tween(widget, 0.15, lambda t: paint(1 - t, 1 - t),
                                          done=lambda: (box.set_visible(False),
                                                        canvas.draw_idle()))
                return
            state["now"] = target
            box.set_text(target[2])
            box.xy = target[1]
            box.set_visible(True)
            state["stop"] = tween(widget, 0.22, lambda t: paint(t, t))

        def move(event):
            if not getattr(figure, "ready", False) or event.inaxes is not axis:
                if state["now"] is not None and event.inaxes is None:
                    show(None)
                return
            for target in targets:
                if target[0](event):
                    if target is not state["now"]:
                        show(target)
                    return
            if state["now"] is not None:
                show(None)
        canvas.mpl_connect("motion_notify_event", move)
        canvas.mpl_connect("figure_leave_event", lambda e: show(None))

    def point_hit(self, axis, x, y, radius=16):
        def hit(event):
            px, py = axis.transData.transform((x, y))
            return (px - event.x) ** 2 + (py - event.y) ** 2 <= radius ** 2
        return hit

    def line(self, parent, labels, values, title, ylabel="Nilai Akhir", top=100,
             height=380, digits=2, zoomable=False, filled=False):
        figure, axis = self._figure(parent, height, title)
        self.backdrop(axis)
        values = [float(v) for v in values]
        count = len(values)
        positions = list(range(count))
        # transisi perbandingan: bila data berubah, garis bergeser dari nilai sebelumnya
        key = (title, filled)
        previous = self.memory.get(key)
        self.memory[key] = list(values)
        start = None
        if previous and previous != values:
            start = (previous + [0.0] * count)[:count]
        xs_c, ys_c = self.smooth(values)
        (curve,) = axis.plot([], [], color=PRIMARY, linewidth=2.8, solid_capstyle="round",
                             zorder=3)
        (dots,) = axis.plot([], [], linestyle="none", marker="o", markersize=8,
                            markerfacecolor=SECONDARY, markeredgecolor=self.pick(CARD),
                            markeredgewidth=1.6, zorder=4)
        notes = []
        for x, y in zip(positions, values):
            text = f"{y:.2f}" if digits == 2 and top <= 4 else fmt(y, digits)
            notes.append(axis.annotate(text, (x, y), textcoords="offset points",
                                       xytext=(0, 10), ha="center", color=self.pick(TEXT),
                                       fontsize=9, zorder=5))
        gradient = None
        if filled:
            tint = np.array([int(SECONDARY[i:i + 2], 16) / 255 for i in (1, 3, 5)])
            ramp = np.zeros((128, 1, 4))
            ramp[..., :3] = tint
            ramp[:, 0, 3] = np.linspace(0.02, 0.62, 128)
            gradient = axis.imshow(ramp, extent=(-0.5, count - 0.5, 0, top * 1.12), origin="lower",
                                   aspect="auto", zorder=2, interpolation="bilinear")
        axis.set_xticks(positions)
        axis.set_xticklabels([self._short(t, 22) for t in labels], rotation=25, ha="right")
        axis.set_xlim(-0.5, count - 0.5)
        axis.set_ylim(0, top * 1.12)
        axis.set_ylabel(ylabel, color=self.pick(MUTED))
        self.soft_grid(axis)
        self._embed(parent, figure, height, (axis, count, False) if zoomable else None)
        self.tooltip(figure, axis, [
            (self.point_hit(axis, x, y), (x, y), f"{labels[x].replace(chr(10), ' ')}\n{fmt(y)}")
            for x, y in zip(positions, values)])
        clip = []

        def draw_area(xs, ys):
            while clip:
                clip.pop().remove()
            if gradient is not None:
                poly = axis.fill_between(xs, ys, facecolor="none", edgecolor="none", linewidth=0)
                clip.append(poly)
                gradient.set_clip_path(poly.get_paths()[0], axis.transData)

        def place(elapsed):
            t = min(1.0, elapsed / 1.1)
            t = 1 - (1 - t) ** 3
            if start is not None:      # morph dari nilai lama ke nilai baru
                now = [a + (b - a) * t for a, b in zip(start, values)]
                xs, ys = self.smooth(now)
                curve.set_data(xs, ys)
                dots.set_data(positions, now)
                for note, x, y in zip(notes, positions, now):
                    note.xy = (x, y)
                    note.set_visible(t >= 1)
                if filled:
                    draw_area(xs, ys)
            elif filled:               # area naik dari dasar
                ys = ys_c * t
                curve.set_data(xs_c, ys)
                dots.set_data(positions, [v * t for v in values])
                for note, x, y in zip(notes, positions, values):
                    note.xy = (x, y * t)
                    note.set_visible(t >= 1)
                draw_area(xs_c, ys)
            else:                      # garis tergambar dari kiri ke kanan
                reach = t * (count - 1)
                last = int(round(t * (len(xs_c) - 1)))
                curve.set_data(xs_c[:last + 1], ys_c[:last + 1])
                shown = [x for x in positions if x <= reach + 1e-9]
                dots.set_data(shown, [values[x] for x in shown])
                for index, note in enumerate(notes):
                    note.set_visible(index <= reach + 1e-9)
        self.animate(figure, place, 1.1, self.delay)
        return figure

    @staticmethod
    def animate(figure, place, total, delay=200):
        """Jalankan place(detik) tiap frame; tata letak dikunci selama animasi."""
        canvas = figure.canvas
        widget = canvas.get_tk_widget()
        figure.ready = False
        place(0)
        began = []

        def update(_):
            if not began:
                canvas.draw()
                figure.set_layout_engine("none")
                began.append(time.perf_counter())
            place(min(total, time.perf_counter() - began[0]))
            canvas.draw()

        def finish():
            place(total)
            figure.set_layout_engine("constrained")
            canvas.draw()
            figure.ready = True

        tween(widget, total, update, delay=delay, done=finish)

    def grow(self, figure, bars, texts, scores):
        """Batang tumbuh dari kiri secara berurutan, angkanya ikut bergulir."""
        total, each = 1.1, 0.7
        stagger = (total - each) / max(1, len(scores) - 1)

        def place(elapsed):
            for index, (bar, text, score) in enumerate(zip(bars, texts, scores)):
                local = min(1.0, max(0.0, (elapsed - index * stagger) / each))
                width = score * (1 - (1 - local) ** 3)
                bar.set_width(width)
                text.xy = (width, text.xy[1])
                text.set_text(fmt(score) if local >= 1 else f"{width:.0f}")
        self.animate(figure, place, total, self.delay)

    def area(self, parent, labels, values, title, **options):
        return self.line(parent, labels, values, title, filled=True, **options)

    def donut(self, parent, letters, title, height=440):
        """Sebaran nilai huruf sebagai diagram donut yang berputar terbuka."""
        counts = [(x, letters.count(x)) for x in LETTERS if x in letters]
        total = len(letters)
        palette = dict(zip(LETTERS, ["#2F6BFF", "#5C8BFF", "#7B7CFF", "#9F85F7", "#B7A2FF",
                                     "#D7A6F5", "#F5A524", "#F5855A", "#EF5260"]))
        figure, axis = self._figure(parent, height, title)
        wedges, _ = axis.pie([n for _, n in counts], startangle=90, counterclock=False,
                             colors=[palette[x] for x, _ in counts],
                             wedgeprops={"width": 0.36, "edgecolor": self.pick(CARD),
                                         "linewidth": 2})
        axis.set_aspect("equal")
        center = axis.text(0, 0.08, "0", ha="center", va="center", fontsize=30,
                           fontweight="bold", color=self.pick(TEXT))
        axis.text(0, -0.2, "mata kuliah", ha="center", va="center", fontsize=10,
                  color=self.pick(MUTED))
        axis.legend(wedges, [f"{x}   {n} MK  ({n / total:.0%})" for x, n in counts],
                    loc="center left", bbox_to_anchor=(1.0, 0.5), frameon=False,
                    labelcolor=self.pick(TEXT), fontsize=10)
        self._embed(parent, figure, height)

        def place(elapsed):
            t = 1 - (1 - elapsed / 1.1) ** 3
            done = 0
            for wedge, (_, n) in zip(wedges, counts):
                wedge.set_theta1(90 - 360 * (done + n) / total * t)
                wedge.set_theta2(90 - 360 * done / total * t)
                wedge.set_visible(t > 0)
                done += n
            center.set_text(str(round(total * t)))
        self.wedge_tooltip(figure, axis, wedges, counts, total)
        self.animate(figure, place, 1.1, self.delay)
        return figure

    def wedge_tooltip(self, figure, axis, wedges, counts, total):
        """Tooltip donut: mengikuti kursor di atas irisan."""
        targets = []
        for wedge, (letter, n) in zip(wedges, counts):
            angle = math.radians((wedge.theta1 + wedge.theta2) / 2)
            targets.append((lambda e, w=wedge: w.contains(e)[0],
                            (0.82 * math.cos(angle), 0.82 * math.sin(angle)),
                            f"Nilai {letter}: {n} MK ({n / total:.0%})"))
        self.tooltip(figure, axis, targets)

    def horizontal_bar(self, parent, labels, values, title, zoomable=False):
        pairs = sorted(zip(labels, values), key=lambda p: p[1], reverse=True)
        height = max(380, 42 * len(pairs) + 110)
        if zoomable:
            height = min(height, 520)  # seluruh data muat, detail dilihat lewat zoom
        figure, axis = self._figure(parent, height, title)
        self.backdrop(axis)
        scores = [p[1] for p in pairs]
        positions = range(len(pairs))
        bars = axis.barh(list(positions), scores, height=0.62,
                         color=[self.score_color(v) for v in scores])
        axis.set_yticks(list(positions))
        axis.set_yticklabels([self._short(p[0], 32) for p in pairs])
        axis.invert_yaxis()  # indeks 0 (nilai tertinggi) berada paling atas
        texts = axis.bar_label(bars, labels=[fmt(v) for v in scores], padding=5,
                               color=self.pick(TEXT), fontsize=9)
        axis.set_xlim(0, 110)
        axis.set_xlabel("Nilai Akhir  (hijau ≥85 · ungu ≥70 · kuning ≥55 · merah <55)",
                        color=self.pick(MUTED))
        self.soft_grid(axis, "x")
        self._embed(parent, figure, height,
                           (axis, len(pairs), True) if zoomable else None)
        self.tooltip(figure, axis, [
            (lambda e, b=bar: b.contains(e)[0] or (
                0 <= e.xdata <= 110 and abs(e.ydata - (b.get_y() + b.get_height() / 2)) < 0.4),
             (score, index), f"{label.replace(chr(10), ' ')}\n{fmt(score)}")
            for index, (bar, (label, score)) in enumerate(zip(bars, pairs))])
        self.grow(figure, bars, texts, scores)
        return figure


# ============================================================
# KOMPONEN UI
# ============================================================
class Page(ctk.CTkScrollableFrame):
    """Dasar semua halaman. Halaman dibangun ulang tiap dibuka agar selalu terbaru."""
    title = ""
    white = False           # True: halaman putih premium (selalu tema terang)
    grid_background = False  # True: latar kisi lembut

    def __init__(self, master, app):
        super().__init__(master, fg_color=WHITE_BG if self.white else BG, corner_radius=0)
        self.app = app
        ChartManager.light = self.white
        self.grid_columnconfigure(0, weight=1)
        self.next_row = 0
        self.shade = 0
        self.shade_pending = False
        self.covers = []
        self.animated = getattr(app, "reveal_next", False)
        self.grid_canvas = None
        if self.grid_background:
            self.make_grid()
        self.build()
        self._parent_canvas.configure(yscrollcommand=self.on_scroll)
        if self.covers:
            self.after(60, self.start_reveals)

    def page_color(self, shade=None):
        shade = self.shade if shade is None else shade
        if self.white:
            return mix(WHITE_BG, WHITE_SCROLLED, shade / 20)
        return mix(mode_color(BG), mode_color(BG_SCROLLED), shade / 20)

    def tone(self, color):
        """Warna sesuai tema halaman (halaman putih selalu memakai varian terang)."""
        return resolve(color, self.white)

    def make_grid(self):
        """Latar kisi lembut di belakang seluruh kartu."""
        canvas = tk.Canvas(self, highlightthickness=0, bg=self.page_color())
        canvas.place(x=0, y=0, relwidth=1, relheight=1)
        tk.Misc.lower(canvas)
        for position in range(0, 3200, 40):
            canvas.create_line(position, 0, position, 4200, tags="grid")
            canvas.create_line(0, position, 3200, position, tags="grid")
        self.grid_canvas = canvas
        self.paint_grid()

    def paint_grid(self):
        if self.grid_canvas is not None:
            self.grid_canvas.configure(bg=self.page_color())
            self.grid_canvas.itemconfigure(
                "grid", fill=mix(self.page_color(), self.tone(MUTED), 0.13))

    # ---------- efek muncul bertahap (staggered / scroll reveal) ----------
    def cover(self, widget):
        """Tutup widget dengan tirai; dibuka bertahap saat masuk layar."""
        if not self.animated or widget is None:
            return
        curtain = tk.Frame(self, bg=self.page_color())
        curtain.place(in_=widget, x=0, y=0, relwidth=1, relheight=1)
        curtain.lift()
        self.covers.append([widget, curtain])

    def visible(self, widget):
        try:
            top = self._parent_canvas.winfo_rooty()
            bottom = top + self._parent_canvas.winfo_height()
            return widget.winfo_rooty() < bottom - 24
        except TclError:
            return False

    def start_reveals(self):
        if not self.winfo_exists():
            return
        order = 0
        for entry in list(self.covers):
            if self.visible(entry[0]):
                self.open_cover(entry, order * 110)
                order += 1

    def check_reveals(self):
        order = 0
        for entry in list(self.covers):
            if self.visible(entry[0]):
                self.open_cover(entry, order * 90)
                order += 1

    def open_cover(self, entry, delay=0):
        if entry not in self.covers:
            return
        self.covers.remove(entry)
        widget, curtain = entry

        def update(t):
            curtain.place(in_=widget, x=0, rely=1.0, relwidth=1,
                          relheight=max(0.001, 1 - t), anchor="sw")
        tween(curtain, 0.6, update, delay=delay, done=curtain.destroy)

    def build(self):
        raise NotImplementedError

    def on_scroll(self, first, last):
        """Warna latar bergeser mengikuti posisi gulir."""
        self._scrollbar.set(first, last)
        first, last = float(first), float(last)
        if self.covers:
            self.check_reveals()
        hidden = 1 - (last - first)
        shade = round(min(1.0, first / hidden) * 20) if hidden > 0.001 else 0
        if shade != self.shade:
            self.shade = shade
            if not self.shade_pending:
                self.shade_pending = True
                self.after(30, self.apply_shade)

    def apply_shade(self):
        self.shade_pending = False
        if not self.winfo_exists():
            return
        color = self.page_color()
        self.configure(fg_color=color)
        self.paint_grid()
        for _, curtain in self.covers:
            curtain.configure(bg=color)
        stack = list(self.winfo_children())
        while stack:
            widget = stack.pop()
            if isinstance(widget, GradientCard):
                widget.set_outside(color)
            else:
                stack.extend(widget.winfo_children())

    def add(self, widget, **options):
        settings = {"sticky": "ew", "padx": 20, "pady": 8}
        settings.update(options)
        widget.grid(row=self.next_row, column=0, **settings)
        self.next_row += 1
        self.cover(widget.master if isinstance(widget, CardBody) else widget)
        return widget

    def card(self, title=""):
        frame = self.add(self.panel_frame(self))
        if title:
            self.label(frame, title, 15, True).pack(anchor="w", padx=16, pady=(12, 4))
        return frame

    def panel_frame(self, master, lift=False):
        return GradientCard(master, light=self.white, lift=lift).body

    def label(self, parent, text, size=13, bold=False, color=TEXT, **options):
        return ctk.CTkLabel(parent, text=text, text_color=self.tone(color),
                            font=self.app.font(size, bold), **options)

    def button(self, parent, text, command, color=PRIMARY, hover=PRIMARY_HOVER, width=130):
        return RippleButton(parent, text=text, command=command, fg_color=self.tone(color),
                            hover_color=self.tone(hover), width=width, height=34,
                            corner_radius=8,
                            text_color=self.tone(TEXT) if color == NEUTRAL else "#FFFFFF",
                            font=self.app.font(13, True))

    def entry(self, parent, value="", width=200, placeholder=""):
        widget = ctk.CTkEntry(parent, width=width, height=34, fg_color=self.tone(INPUT),
                              border_color=self.tone(BORDER), text_color=self.tone(TEXT),
                              placeholder_text=placeholder, font=self.app.font(13))
        widget.bind("<FocusIn>", lambda _: widget.configure(border_color=PRIMARY), add="+")
        widget.bind("<FocusOut>", lambda _: widget.configure(
            border_color=self.tone(BORDER)), add="+")
        if value != "":
            widget.insert(0, value)
        return widget

    def menu(self, parent, values, command=None, width=170, value=None):
        widget = ctk.CTkOptionMenu(parent, values=values, command=command, width=width,
                                   height=34, fg_color=self.tone(NEUTRAL),
                                   button_color=self.tone(NEUTRAL),
                                   button_hover_color=self.tone(NEUTRAL_HOVER),
                                   text_color=self.tone(TEXT), dropdown_fg_color=self.tone(CARD),
                                   dropdown_text_color=self.tone(TEXT),
                                   dropdown_hover_color=self.tone(NEUTRAL),
                                   dynamic_resizing=False, font=self.app.font(13))
        widget.set(value if value is not None else values[0])
        return widget

    def row_of(self, parent):
        frame = ctk.CTkFrame(parent, fg_color="transparent")
        frame.pack(fill="x", padx=12, pady=6)
        return frame

    def field(self, parent, row, column, text, widget):
        self.label(parent, text, 12, color=MUTED).grid(row=row * 2, column=column,
                                                       sticky="w", padx=8)
        widget.grid(row=row * 2 + 1, column=column, sticky="ew", padx=8, pady=(0, 8))
        parent.grid_columnconfigure(column, weight=1)
        return widget

    def stats(self, items, columns=4):
        """Card statistik; jumlah kolom menyesuaikan lebar jendela."""
        holder = self.add(ctk.CTkFrame(self, fg_color="transparent"), padx=14, pady=2)
        cards = []
        for title, value, color in items:
            card = self.panel_frame(holder, lift=True)
            top = ctk.CTkFrame(card, fg_color="transparent")
            top.pack(fill="x", padx=16, pady=(12, 0))
            ctk.CTkFrame(top, width=8, height=8, corner_radius=4, fg_color=color).pack(
                side="left", padx=(0, 8))
            self.label(top, title.upper(), 11, True, MUTED).pack(side="left")
            number = self.label(card, "", 28, True)
            number.pack(anchor="w", padx=16, pady=(2, 12))
            roll_number(number, value)
            self.cover(card.master)
            cards.append(card)
        state = {"columns": 0}

        def arrange(count):
            if count == state["columns"]:
                return
            state["columns"] = count
            for index in range(columns):
                holder.grid_columnconfigure(index, weight=1 if index < count else 0,
                                            uniform="stat" if index < count else "")
            for index, card in enumerate(cards):
                card.grid(row=index // count, column=index % count, sticky="nsew",
                          padx=6, pady=6)

        arrange(columns)
        holder.bind("<Configure>", lambda e: arrange(
            max(2, min(columns, int(e.width / (210 * holder._get_widget_scaling()))))))
        return holder

    def table(self, parent, columns, rows, widths, height=10, on_double=None):
        """Treeview dengan sorting per kolom dan scrollbar dua arah.

        rows: daftar (id, [nilai]).
        """
        frame = ctk.CTkFrame(parent, fg_color="transparent")
        frame.pack(fill="both", expand=True, padx=12, pady=(4, 12))
        frame.grid_columnconfigure(0, weight=1)
        tree = ttk.Treeview(frame, columns=columns, show="headings", height=height,
                            style="Light.Treeview" if self.white else "App.Treeview",
                            selectmode="browse")
        scale = frame._get_widget_scaling()
        for column, width in zip(columns, widths):
            tree.column(column, width=int(width * scale), minwidth=int(width * scale),
                        stretch=True, anchor="w" if width >= 150 else "center")
        direction = {}

        def sort_key(item, column):
            text = str(tree.set(item, column))
            try:
                return 0, float(text), ""
            except ValueError:
                return 1, 0.0, text.lower()

        def sort(column):
            reverse = direction.get(column, False)
            direction[column] = not reverse
            items = sorted(tree.get_children(), key=lambda i: sort_key(i, column),
                           reverse=reverse)
            for position, item in enumerate(items):
                tree.move(item, "", position)
            for name in columns:
                arrow = (" ▼" if reverse else " ▲") if name == column else ""
                tree.heading(name, text=name + arrow)

        for column in columns:
            tree.heading(column, text=column, command=lambda c=column: sort(c))
        for item_id, values in rows:
            tree.insert("", "end", iid=item_id, values=values)
        vertical = ctk.CTkScrollbar(frame, command=tree.yview)
        horizontal = ctk.CTkScrollbar(frame, orientation="horizontal", command=tree.xview)
        tree.configure(yscrollcommand=vertical.set, xscrollcommand=horizontal.set)
        tree.grid(row=0, column=0, sticky="nsew")
        vertical.grid(row=0, column=1, sticky="ns")
        horizontal.grid(row=1, column=0, sticky="ew")
        self.row_effects(tree)
        if on_double:
            tree.bind("<Double-1>", lambda e: tree.identify_row(e.y)
                      and on_double(tree.identify_row(e.y)))
        if not rows:
            self.label(frame, "Belum ada data untuk ditampilkan.", color=MUTED).grid(
                row=2, column=0, pady=6)
        return tree

    def row_effects(self, tree):
        """Baris menyala halus saat disorot; tree.flash(id) menandai baris yang baru disimpan."""
        base = self.tone(CARD)
        state = {"item": None, "stop": None, "flash": None}
        tree.tag_configure("hover", background=base)
        tree.tag_configure("flash", background=base)

        def hover(item):
            if item == state["item"]:
                return
            old, state["item"] = state["item"], item
            if state["stop"]:
                state["stop"]()
            if old and tree.exists(old) and "flash" not in tree.item(old, "tags"):
                tree.item(old, tags=())
            if item and "flash" not in tree.item(item, "tags"):
                tree.item(item, tags=("hover",))
                goal = mix(base, PRIMARY, 0.14)
                state["stop"] = tween(tree, 0.18, lambda t: tree.tag_configure(
                    "hover", background=mix(base, goal, t)))

        def flash(item):
            if not tree.exists(item):
                return
            tree.see(item)
            tree.item(item, tags=("flash",))
            glow = mix(base, SUCCESS, 0.45)

            def update(t):
                tree.tag_configure("flash", background=mix(glow, base, t))

            def done():
                if tree.exists(item):
                    tree.item(item, tags=())
            tween(tree, 1.6, update, delay=150, done=done)

        tree.bind("<Motion>", lambda e: hover(tree.identify_row(e.y)), add="+")
        tree.bind("<Leave>", lambda e: hover(None), add="+")
        tree.flash = flash

    def empty(self, message, button_text=None, target=None):
        card = self.card()
        self.label(card, message, 14, color=MUTED, wraplength=600).pack(pady=(28, 12), padx=20)
        if button_text:
            self.button(card, button_text, lambda: self.app.show(target), width=180).pack(
                pady=(0, 24))


# ============================================================
# HALAMAN
# ============================================================
DAYS = ["Senin", "Selasa", "Rabu", "Kamis", "Jumat", "Sabtu", "Minggu"]
MONTHS = ["Januari", "Februari", "Maret", "April", "Mei", "Juni", "Juli", "Agustus",
          "September", "Oktober", "November", "Desember"]


def greeting(now=None):
    hour = (now or datetime.now()).hour
    if hour < 11:
        return "Selamat pagi"
    if hour < 15:
        return "Selamat siang"
    if hour < 19:
        return "Selamat sore"
    return "Selamat malam"


def long_date(now=None):
    now = now or datetime.now()
    return f"{DAYS[now.weekday()]}, {now.day} {MONTHS[now.month - 1]} {now.year}  ·  {now:%H:%M}"


def ago(stamp):
    """Waktu relatif singkat untuk catatan aktivitas."""
    try:
        seconds = (datetime.now() - datetime.fromisoformat(stamp)).total_seconds()
    except ValueError:
        return ""
    if seconds < 60:
        return "baru saja"
    if seconds < 3600:
        return f"{int(seconds // 60)} menit lalu"
    if seconds < 86400:
        return f"{int(seconds // 3600)} jam lalu"
    if seconds < 172800:
        return "kemarin"
    return f"{int(seconds // 86400)} hari lalu"


class Gauge(tk.Canvas):
    """Busur ukur yang terisi bertahap, angka di tengahnya ikut bergulir."""

    def __init__(self, master, value, maximum, color, caption, size=150, background="#FFFFFF",
                 digits=1):
        pixels = round(size * master._get_widget_scaling())
        super().__init__(master, width=pixels, height=pixels, highlightthickness=0,
                         bg=background)
        self.pixels, self.value, self.maximum = pixels, value, maximum
        self.color, self.caption, self.digits = color, caption, digits
        tween(self, 1.1, self.draw, delay=250)
        self.draw(0)

    def draw(self, t):
        c, size = self, self.pixels
        c.delete("all")
        pad, width = size * 0.1, max(8, size // 11)
        box = (pad, pad, size - pad, size - pad)
        c.create_arc(*box, start=210, extent=-240, style="arc", outline=BORDER[0], width=width)
        share = 0 if not self.maximum else min(1.0, self.value / self.maximum) * t
        if share > 0:
            c.create_arc(*box, start=210, extent=-240 * share, style="arc", outline=self.color,
                         width=width)
        shown = "-" if self.value is None else f"{self.value * t:.{self.digits}f}"
        c.create_text(size / 2, size * 0.47, text=shown, fill=TEXT[0],
                      font=("Helvetica", int(size / 7), "bold"))
        c.create_text(size / 2, size * 0.68, text=self.caption, fill=MUTED[0],
                      font=("Helvetica", max(8, int(size / 17))))


class Dashboard(Page):
    title = "Dashboard"
    white = True

    def build(self):
        app = self.app
        if not app.students.active_period():
            self.empty(f"Selamat datang, {app.students.username}! Tambahkan semester untuk mulai.",
                       "Tambah Semester", "Akun & Semester")
            return
        combined = app.combined
        chosen = app.selected_periods()
        courses = [c for p in chosen for c in app.courses.all(*p)]
        s = app.grades.summary(courses)
        self.summary = s
        self.hero(combined, chosen, s)
        if combined:
            self.selector(chosen)
        # tiga kartu ringkasan
        holder = self.add(ctk.CTkFrame(self, fg_color="transparent"), padx=14, pady=2)
        cards = [self.overview_card(holder, s), self.average_card(holder, s),
                 self.gpa_card(holder, s, combined)]
        self.flow(holder, cards, 240)
        # grafik + aktivitas + aksi cepat
        lower = self.add(ctk.CTkFrame(self, fg_color="transparent"), padx=14, pady=2)
        lower.grid_columnconfigure(0, weight=3, uniform="low")
        lower.grid_columnconfigure(1, weight=2, uniform="low")
        chart = self.panel_frame(lower)
        chart.master.grid(row=0, column=0, sticky="nsew", padx=6, pady=6)
        self.cover(chart.master)
        self.chart_card(chart, chosen, courses, combined)
        side = ctk.CTkFrame(lower, fg_color="transparent")
        side.grid(row=0, column=1, sticky="nsew")
        activity = self.panel_frame(side, lift=True)
        activity.master.pack(fill="x", padx=6, pady=6)
        self.cover(activity.master)
        self.activity_card(activity)
        actions = self.panel_frame(side, lift=True)
        actions.master.pack(fill="x", padx=6, pady=6)
        self.cover(actions.master)
        self.action_card(actions)
        self.tick()

    # ---------- hero ----------
    def hero(self, combined, chosen, s):
        app = self.app
        height = 168
        canvas = tk.Canvas(self, height=height, highlightthickness=0, bg=WHITE_BG)
        self.add(canvas, padx=20, pady=(14, 8))
        self.hero_canvas = canvas
        period = (f"{len(chosen)} semester digabungkan" if combined
                  else period_label(app.students.active_period()))
        label = "IPK" if combined else "IPS"
        text, _ = app.grades.indicator(s["ips"])
        summary = (f"{period}   ·   {label} {s['ips']:.2f}   ·   {text}" if s["ips"] is not None
                   else f"{period}   ·   Belum ada nilai lengkap")
        family = app.family
        canvas.create_text(30, 34, anchor="w", fill="#DCE6FF", font=(family, 11), tags="clock",
                           text=long_date())
        canvas.create_text(30, 72, anchor="w", fill="#FFFFFF", font=(family, 20, "bold"),
                           text=f"{greeting()}, {app.students.username}!")
        canvas.create_text(30, 108, anchor="w", fill="#EAF0FF", font=(family, 12), text=summary)
        canvas.create_text(30, 134, anchor="w", fill="#C9D7FF", font=(family, 10),
                           text="Pantau perkembangan nilai Anda hari ini.")
        menu = self.menu(canvas, ["Semester Aktif", "Semester Gabungan"], self.change_view, 190,
                         "Semester Gabungan" if combined else "Semester Aktif")
        self.menu_window = canvas.create_window(0, 0, window=menu, anchor="ne")
        canvas.bind("<Configure>", lambda e: self.paint_hero(e.width, e.height))
        self.hero_size = None

    def paint_hero(self, width, height):
        if width < 50 or (width, height) == self.hero_size:
            return
        self.hero_size = (width, height)
        canvas = self.hero_canvas
        small = (max(2, width // 6), max(2, height // 6))
        grad = Image.new("RGB", small)
        pixels = grad.load()
        a, b, c = ((0x25, 0x63, 0xEB), (0x6D, 0x4A, 0xE8), (0x08, 0x91, 0xB2))
        for x in range(small[0]):
            for y in range(small[1]):
                p = x / small[0] * 0.8 + y / small[1] * 0.2
                first, second, q = (a, b, p * 2) if p < 0.5 else (b, c, (p - 0.5) * 2)
                pixels[x, y] = tuple(round(u + (v - u) * q) for u, v in zip(first, second))
        glow = Image.new("RGB", small, (0, 0, 0))
        ImageDraw.Draw(glow).ellipse((small[0] * 0.55, -small[1] * 0.5, small[0] * 1.05,
                                      small[1] * 0.9), fill=(120, 150, 255))
        glow = glow.filter(ImageFilter.GaussianBlur(small[1] * 0.18))
        grad = Image.blend(grad, Image.composite(glow, grad, glow.convert("L")), 0.45)
        grad = grad.resize((width, height), Image.BILINEAR)
        mask = Image.new("L", (width * 2, height * 2), 0)
        ImageDraw.Draw(mask).rounded_rectangle((0, 0, width * 2 - 1, height * 2 - 1),
                                               radius=36, fill=255)
        mask = mask.resize((width, height), Image.LANCZOS)
        image = Image.new("RGB", (width, height), self.page_color())
        image.paste(grad, (0, 0), mask)
        self.hero_photo = ImageTk.PhotoImage(image, master=canvas)
        canvas.delete("backdrop")
        canvas.create_image(0, 0, anchor="nw", image=self.hero_photo, tags="backdrop")
        canvas.tag_lower("backdrop")
        canvas.coords(self.menu_window, width - 24, 22)

    def tick(self):
        """Dashboard dinamis: tanggal dan jam di hero diperbarui otomatis."""
        if not self.winfo_exists():
            return
        self.hero_canvas.itemconfigure("clock", text=long_date())
        self.after(20000, self.tick)

    def selector(self, chosen):
        view = self.card("Semester yang digabungkan")
        grid = self.row_of(view)
        self.checks = {}
        for index, period in enumerate(self.app.students.periods()):
            label = period_label(period)
            check = AnimatedCheckBox(grid, label, self.app.font(13), self.toggle,
                                     background=CARD[0])
            if label not in self.app.chart_excluded:
                check.select()
            check.grid(row=index // 3, column=index % 3, sticky="w", padx=10, pady=5)
            self.checks[label] = check

    def flow(self, holder, cards, minimum):
        """Susun kartu dalam beberapa kolom sesuai lebar yang tersedia."""
        state = {"columns": 0}
        total = len(cards)

        def arrange(count):
            if count == state["columns"]:
                return
            state["columns"] = count
            for index in range(total):
                holder.grid_columnconfigure(index, weight=1 if index < count else 0,
                                            uniform="flow" if index < count else "")
            for index, card in enumerate(cards):
                card.master.grid(row=index // count, column=index % count, sticky="nsew",
                                 padx=6, pady=6)
        arrange(total)
        holder.bind("<Configure>", lambda e: arrange(
            max(1, min(total, int(e.width / (minimum * holder._get_widget_scaling()))))))
        for card in cards:
            self.cover(card.master)

    # ---------- kartu ----------
    def heading(self, card, text, caption):
        self.label(card, text, 15, True).pack(anchor="w", padx=18, pady=(14, 0))
        self.label(card, caption, 11, color=MUTED).pack(anchor="w", padx=18, pady=(0, 6))

    def overview_card(self, holder, s):
        card = self.panel_frame(holder, lift=True)
        self.heading(card, "Ringkasan Akademik", "Gambaran perkuliahan Anda")
        grid = ctk.CTkFrame(card, fg_color="transparent")
        grid.pack(fill="x", padx=14, pady=(2, 8))
        grid.grid_columnconfigure((0, 1), weight=1, uniform="ov")
        items = [("Mata Kuliah", str(s["count"]), PRIMARY), ("Total SKS", str(s["sks"]), SECONDARY),
                 ("Lulus", str(s["passed"]), SUCCESS), ("Tidak Lulus", str(s["failed"]), DANGER)]
        for index, (title, value, color) in enumerate(items):
            box = ctk.CTkFrame(grid, fg_color=INPUT[0], corner_radius=12)
            box.grid(row=index // 2, column=index % 2, sticky="nsew", padx=4, pady=4)
            number = self.label(box, "", 24, True, color)
            number.pack(anchor="w", padx=12, pady=(8, 0))
            roll_number(number, value)
            self.label(box, title, 11, color=MUTED).pack(anchor="w", padx=12, pady=(0, 8))
        done = s["passed"] + s["failed"]
        rate = s["passed"] / done if done else 0
        self.label(card, f"Tingkat kelulusan {rate * 100:.0f}%", 11, color=MUTED).pack(
            anchor="w", padx=18)
        bar = ctk.CTkProgressBar(card, height=8, progress_color=SUCCESS, fg_color=BORDER[0])
        bar.set(0)
        bar.pack(fill="x", padx=18, pady=(2, 16))
        tween(bar, 1.0, lambda t: bar.set(rate * t), delay=300)
        return card

    def average_card(self, holder, s):
        card = self.panel_frame(holder, lift=True)
        self.heading(card, "Rata-rata Nilai", "Dari seluruh nilai akhir")
        average = s["average"]
        color = ChartManager.score_color(average) if average is not None else MUTED
        Gauge(card, average, 100, color, "dari 100", size=150,
              background=CARD[0]).pack(pady=(0, 4))
        for caption, row in (("Tertinggi", s["best"]), ("Terendah", s["worst"])):
            value = f"{row['name']} ({fmt(row['final'])}, {row['letter']})" if row else "-"
            self.label(card, f"{caption}: {value}", 11, color=MUTED, wraplength=230,
                       justify="left").pack(anchor="w", padx=18, pady=1)
        ctk.CTkFrame(card, height=12, fg_color="transparent").pack()
        return card

    def gpa_card(self, holder, s, combined):
        app = self.app
        card = self.panel_frame(holder, lift=True)
        label = "IPK" if combined else "IPS"
        self.heading(card, "Ringkasan " + label, "Indeks prestasi" + (" kumulatif" if combined else " semester"))
        number = self.label(card, "", 44, True, PRIMARY)
        number.pack(anchor="w", padx=18)
        roll_number(number, "-" if s["ips"] is None else f"{s['ips']:.2f}")
        text, color = app.grades.indicator(s["ips"])
        self.label(card, text, 13, True, color).pack(anchor="w", padx=18, pady=(0, 6))
        target = app.store.settings["target_ips"]
        ratio = min(1.0, (s["ips"] or 0) / target) if target > 0 else 0
        percent = self.label(card, "", 11, color=MUTED)
        percent.pack(anchor="w", padx=18)
        goal = f"Target {label} {target:.2f}  ·  tercapai "
        tween(percent, 1.0, lambda t: percent.configure(text=f"{goal}{ratio * 100 * t:.0f}%"),
              delay=200)
        bar = ctk.CTkProgressBar(card, height=10, fg_color=BORDER[0],
                                 progress_color=SUCCESS if ratio >= 1 else PRIMARY)
        bar.set(0)
        bar.pack(fill="x", padx=18, pady=(2, 8))
        tween(bar, 1.0, lambda t: bar.set(ratio * t), delay=250)
        previous = [p for p in app.students.periods()
                    if not combined and period_key(p) < period_key(app.students.active_period())
                    and app.grades.summary(app.courses.all(*p))["ips"] is not None]
        if previous and s["ips"] is not None:
            before = app.grades.summary(app.courses.all(*previous[-1]))["ips"]
            diff = s["ips"] - before
            self.label(card, f"{'▲' if diff >= 0 else '▼'} {abs(diff):.2f} dari {period_label(previous[-1])}",
                       11, True, SUCCESS if diff >= 0 else DANGER, wraplength=230,
                       justify="left").pack(anchor="w", padx=18)
        ctk.CTkFrame(card, height=14, fg_color="transparent").pack()
        return card

    def chart_card(self, card, chosen, courses, combined):
        app = self.app
        self.label(card, "Perkembangan IPK" if combined else "Perkembangan Nilai", 15, True).pack(
            anchor="w", padx=18, pady=(14, 0))
        app.charts.delay = 700   # grafik tergambar setelah kartu terbuka (chart reveal)
        try:
            if combined:
                self.compare(chosen, card)
                return
            graded = [r for r in map(app.grades.evaluate, courses) if r["final"] is not None]
            if graded:
                app.charts.area(card, [r["name"] for r in graded], [r["final"] for r in graded],
                                "Nilai akhir per mata kuliah", height=320)
            else:
                self.label(card, "Grafik muncul setelah ada nilai yang lengkap.",
                           color=MUTED).pack(pady=30)
        finally:
            app.charts.delay = 200

    def compare(self, chosen, chart):
        """Perkembangan IPK dari semester yang digabungkan."""
        labels, values = [], []
        groups = [self.app.courses.all(*period) for period in chosen]
        for period, courses, ipk in zip(chosen, groups, self.app.grades.cumulative(groups)):
            if self.app.grades.summary(courses)["ips"] is not None:
                labels.append(f"{period[0]}\n{period[1]}")
                values.append(ipk)
        if values:
            self.app.charts.area(chart, labels, values, "IPK kumulatif", ylabel="IPK",
                                 top=max(4, max(values)), height=320)
        else:
            self.label(chart, "Belum ada nilai pada semester yang dipilih.",
                       color=MUTED).pack(pady=30)

    def activity_card(self, card):
        self.heading(card, "Aktivitas Terbaru", "Perubahan terakhir pada data Anda")
        log = list(reversed(self.app.store.data.get("activity", [])))[:5]
        if not log:
            self.label(card, "Belum ada aktivitas.", 12, color=MUTED).pack(pady=(4, 18))
            return
        for index, item in enumerate(log):
            row = ctk.CTkFrame(card, fg_color="transparent")
            row.pack(fill="x", padx=18, pady=3)
            ctk.CTkFrame(row, width=8, height=8, corner_radius=4,
                         fg_color=(PRIMARY, SECONDARY, SUCCESS)[index % 3]).pack(
                side="left", padx=(0, 10))
            text = self.label(row, item["text"], 12, wraplength=190, justify="left")
            text.pack(side="left")
            self.label(row, ago(item["t"]), 10, color=MUTED).pack(side="right")
            text.configure(text_color=CARD[0])
            tween(text, 0.5, lambda t, w=text: w.configure(
                text_color=mix(CARD[0], TEXT[0], t)), delay=500 + index * 90)
        ctk.CTkFrame(card, height=12, fg_color="transparent").pack()

    def action_card(self, card):
        self.heading(card, "Aksi Cepat", "Langsung ke pekerjaan berikutnya")
        grid = ctk.CTkFrame(card, fg_color="transparent")
        grid.pack(fill="x", padx=14, pady=(0, 14))
        grid.grid_columnconfigure((0, 1), weight=1, uniform="qa")
        for index, (text, target, color) in enumerate((
                ("Input Nilai", "Input Nilai", PRIMARY), ("Tambah MK", "Mata Kuliah", SECONDARY),
                ("Lihat Grafik", "Grafik Nilai", SUCCESS), ("Riwayat", "Riwayat Akademik", WARNING))):
            button = self.button(grid, text, lambda t=target: self.app.navigate(t), color,
                                 color, 100)
            button.configure(height=40, text_color="#FFFFFF" if color != WARNING else "#1B1448")
            button.grid(row=index // 2, column=index % 2, sticky="ew", padx=4, pady=4)

    def change_view(self, choice):
        self.app.combined = choice == COMBINED
        self.app.refresh()

    def toggle(self):
        hidden = {label for label, check in self.checks.items() if not check.get()}
        self.app.chart_excluded = hidden
        self.app.refresh()


class AccountPage(Page):
    title = "Akun & Semester"

    def build(self):
        card = self.card("Semester")
        form = self.row_of(card)
        active = self.app.students.active_period() or ("", "")
        self.year = self.field(form, 0, 0, "Tahun Akademik", self.entry(
            form, active[0], placeholder="contoh: 2026/2027"))
        self.semester = self.field(form, 0, 1, "Semester", self.entry(
            form, active[1], placeholder="contoh: Semester 1"))
        self.button(card, "Simpan Semester", self.save_period, width=170).pack(
            anchor="w", padx=20, pady=(0, 6))
        self.label(card, "Semester baru tidak menimpa data semester sebelumnya.", 12,
                   color=MUTED).pack(anchor="w", padx=20, pady=(0, 12))

        account = self.card(f"Akun: {self.app.students.username} · NIM {self.app.nim}")
        form = self.row_of(account)
        self.passwords = []
        for column, text in enumerate(("Kata Sandi Lama", "Kata Sandi Baru",
                                       "Ulangi Kata Sandi Baru")):
            widget = self.entry(form)
            widget.configure(show="•")
            self.passwords.append(self.field(form, 0, column, text, widget))
        row = self.row_of(account)
        self.button(row, "Ganti Kata Sandi", self.change_password, width=170).pack(
            side="left", padx=8, pady=(0, 8))
        self.button(row, "Logout", self.app.logout, DANGER, DANGER_HOVER).pack(
            side="left", padx=8, pady=(0, 8))

    def save_period(self):
        values = self.year.get(), self.semester.get()
        if self.app.run(lambda: self.app.students.save(*values)):
            self.app.combined = False
            self.app.chart_period = None
            self.app.refresh("Semester berhasil disimpan.")

    def change_password(self):
        values = [widget.get() for widget in self.passwords]
        if self.app.run(lambda: self.app.accounts.change_password(
                self.app.nim, *values)):
            for widget in self.passwords:
                widget.delete(0, "end")
            self.app.toast("Kata sandi diganti.")


class CoursesPage(Page):
    title = "Mata Kuliah"

    def build(self):
        if not self.app.students.active_period():
            self.empty("Tambahkan semester sebelum menambah mata kuliah.", "Tambah Semester",
                       "Akun & Semester")
            return
        self.selected = None
        card = self.card("Tambah / Edit Mata Kuliah")
        form = self.row_of(card)
        self.name = self.field(form, 0, 0, "Nama Mata Kuliah", self.entry(form, width=420))
        self.sks = self.field(form, 0, 1, "SKS", self.entry(form, width=110))
        form.grid_columnconfigure(0, weight=4)
        actions = self.row_of(card)
        self.save_button = self.button(actions, "Tambah", self.save)
        self.save_button.pack(side="left", padx=8)
        self.button(actions, "Bersihkan", self.clear, NEUTRAL, NEUTRAL_HOVER).pack(side="left")

        if self.app.combined:
            self.label(card, "Mata kuliah baru masuk ke "
                             f"{period_label(self.app.students.active_period())}.",
                       12, color=WARNING).pack(anchor="w", padx=20, pady=(0, 10))
        listing = self.card("Daftar Mata Kuliah (semester gabungan)" if self.app.combined
                            else "Daftar Mata Kuliah (periode aktif)")
        tools = self.row_of(listing)
        self.search = self.entry(tools, self.app.search_text, 240, "Cari nama mata kuliah...")
        self.search.pack(side="left", padx=4)
        self.search.bind("<KeyRelease>", lambda _: self.fill())
        self.button(tools, "Edit", self.edit, width=80).pack(side="left", padx=4)
        self.button(tools, "Hapus", self.delete, DANGER, DANGER_HOVER, 80).pack(side="left",
                                                                                padx=4)
        self.button(tools, "Reset", self.reset, NEUTRAL, NEUTRAL_HOVER, 80).pack(side="left",
                                                                               padx=4)
        self.total = self.label(listing, "", color=SECONDARY, bold=True)
        self.total.pack(anchor="w", padx=16)
        self.holder = ctk.CTkFrame(listing, fg_color="transparent")
        self.holder.pack(fill="both", expand=True)
        self.label(listing, "Klik judul kolom untuk mengurutkan. Klik ganda baris untuk edit.",
                   11, color=MUTED).pack(anchor="w", padx=16, pady=(0, 10))
        self.fill()

    def fill(self):
        self.app.search_text = self.search.get()
        for child in self.holder.winfo_children():
            child.destroy()
        combined = self.app.combined
        rows = []
        for number, course in enumerate(self.app.selected_courses(self.search.get()), 1):
            r = self.app.grades.evaluate(course)
            values = [number, r["name"], r["sks"], fmt(r["uts"]), fmt(r["uas"]),
                      fmt(r["final"]), r["letter"], fmt(r["point"])]
            if combined:
                values.insert(1, period_label((r["year"], r["semester"])))
            rows.append((r["id"], values))
        columns = ["No", "Nama Mata Kuliah", "SKS", "UTS", "UAS", "Akhir", "Huruf", "Bobot"]
        widths = [50, 300, 60, 70, 70, 70, 70, 70]
        if combined:
            columns.insert(1, "Semester")
            widths.insert(1, 200)
        self.tree = self.table(self.holder, columns, rows, widths, on_double=self.edit)
        total = self.app.grades.summary(self.app.selected_courses())
        self.total.configure(text=f"Total: {total['count']} mata kuliah · {total['sks']} SKS")

    def clear(self):
        self.selected = None
        for widget in (self.name, self.sks):
            widget.delete(0, "end")
        self.save_button.configure(text="Tambah")

    def reset(self):
        self.search.delete(0, "end")
        self.fill()

    def current(self, item=None):
        item = item or next(iter(self.tree.selection()), None)
        if not item:
            self.app.toast("Pilih satu mata kuliah di tabel.", WARNING)
        return item

    def edit(self, item=None):
        item = self.current(item)
        if not item:
            return
        course = self.app.courses.get(item)
        self.clear()
        self.selected = item
        self.name.insert(0, course["name"])
        self.sks.insert(0, str(course["sks"]))
        self.save_button.configure(text="Simpan Perubahan")

    def save(self):
        values = (self.name.get(), self.sks.get())
        if self.selected:
            ok = self.app.run(lambda: self.app.courses.update(self.selected, *values))
        else:
            ok = self.app.run(lambda: self.app.courses.add(*values))
        if ok:
            self.app.toast("Mata kuliah berhasil disimpan.")
            self.clear()
            self.fill()

    def delete(self):
        item = self.current()
        if item and self.app.confirm_delete(item):
            self.clear()
            self.fill()


class GradesPage(Page):
    title = "Input Nilai"
    white = True

    def build(self):
        if not self.app.students.active_period():
            self.empty("Tambahkan semester terlebih dahulu.", "Tambah Semester", "Akun & Semester")
            return
        self.selected = None
        self.shown = 0.0
        self.stop_roll = None
        combined = self.app.combined
        courses = self.app.selected_courses()
        self.choices = {f"{c['name']} ({period_label((c['year'], c['semester']))})"
                        if combined else c["name"]: c["id"] for c in courses}

        card = self.card()
        self.form_card = card
        self.label(card, "Input Nilai", 20, True).pack(anchor="w", padx=24, pady=(18, 0))
        self.label(card, "Semester gabungan" if combined else
                   f"Periode aktif: {period_label(self.app.students.active_period())}",
                   12, color=MUTED).pack(anchor="w", padx=24, pady=(0, 8))
        if not courses:
            self.label(card, "Belum ada mata kuliah pada periode aktif.",
                       color=MUTED).pack(padx=24, pady=8)
            self.button(card, "Tambah Mata Kuliah", lambda: self.app.navigate("Mata Kuliah"),
                        width=180).pack(pady=(0, 20))
            self.picker = None
            self.inputs = {}
        else:
            body = ctk.CTkFrame(card, fg_color="transparent")
            body.pack(fill="x", padx=14, pady=(0, 18))
            body.grid_columnconfigure(0, weight=3, uniform="g")
            body.grid_columnconfigure(1, weight=2, uniform="g")
            self.build_form(body)
            self.build_preview(body)

        listing = self.card("Tabel Nilai Mahasiswa")
        self.listing = listing
        filters = self.row_of(listing)
        periods = self.app.students.periods()
        active = self.app.students.active_period()
        self.year = self.menu(filters, ["Semua Tahun"] + sorted({p[0] for p in periods}),
                              lambda _: self.fill(), 140,
                              "Semua Tahun" if combined else active[0])
        self.semester = self.menu(filters, ["Semua Semester"] + sorted({p[1] for p in periods}),
                                  lambda _: self.fill(), 160,
                                  "Semua Semester" if combined else active[1])
        self.search = self.entry(filters, width=200, placeholder="Cari mata kuliah...")
        self.search.bind("<KeyRelease>", lambda _: self.fill())
        for widget in (self.year, self.semester, self.search):
            widget.pack(side="left", padx=4)
        buttons = self.row_of(listing)
        self.button(buttons, "Edit Nilai", self.edit, width=100).pack(side="left", padx=4)
        self.button(buttons, "Hapus", self.delete, DANGER, DANGER_HOVER, 80).pack(side="left", padx=4)
        self.button(buttons, "Reset Filter", self.reset, NEUTRAL, NEUTRAL_HOVER, 110).pack(
            side="left", padx=4)
        self.holder = ctk.CTkFrame(listing, fg_color="transparent")
        self.holder.pack(fill="both", expand=True)
        self.fill()
        if self.picker:
            self.choose(self.picker.get())

    # ---------- formulir ----------
    def build_form(self, body):
        app = self.app
        form = ctk.CTkFrame(body, fg_color="transparent")
        form.grid(row=0, column=0, sticky="nsew", padx=(10, 14))
        form.grid_columnconfigure((0, 1, 2), weight=1, uniform="f")
        self.label(form, "Mata Kuliah", 12, True, MUTED).grid(row=0, column=0, columnspan=3,
                                                              sticky="w", pady=(0, 4))
        self.picker = self.menu(form, list(self.choices), self.choose, 300)
        self.picker.configure(height=44, corner_radius=12, font=app.font(13, True))
        self.picker.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(0, 14), padx=(0, 8))
        self.sks = FloatingEntry(form, "SKS (otomatis)", app, light=True)
        self.sks.grid(row=1, column=2, sticky="ew", pady=(0, 14))
        self.sks.entry.configure(state="disabled")
        self.inputs = {}
        for index, (key, label) in enumerate(COMPONENTS):
            entry = FloatingEntry(form, label if key == "final" else f"Nilai {label}", app,
                                  light=True, command=self.save)
            entry.grid(row=2, column=index, sticky="ew", padx=(0 if index == 0 else 6, 0 if index == 2 else 6))
            entry.entry.bind("<KeyRelease>", lambda _e: self.preview(), add="+")
            self.inputs[key] = entry
        self.message = self.label(form, "Isi nilai 0 - 100. Nilai huruf, bobot, dan status mengikuti Nilai Akhir.",
                                  11, color=MUTED, wraplength=420, justify="left")
        self.message.grid(row=3, column=0, columnspan=3, sticky="w", pady=(10, 14))
        actions = ctk.CTkFrame(form, fg_color="transparent")
        actions.grid(row=4, column=0, columnspan=3, sticky="w")
        self.save_button = self.button(actions, "Simpan Nilai", self.save, width=160)
        self.save_button.configure(height=42, corner_radius=12)
        self.save_button.pack(side="left")
        clear = self.button(actions, "Kosongkan", self.clear, NEUTRAL, NEUTRAL_HOVER, 110)
        clear.configure(height=42, corner_radius=12)
        clear.pack(side="left", padx=10)

    def build_preview(self, body):
        card = self.panel_frame(body)
        card.master.grid(row=0, column=1, sticky="nsew", padx=(0, 10))
        self.label(card, "Pratinjau Nilai", 13, True, MUTED).pack(anchor="w", padx=18, pady=(14, 0))
        self.course_name = self.label(card, "-", 14, True, wraplength=230, justify="left")
        self.course_name.pack(anchor="w", padx=18)
        self.letter_label = self.label(card, "-", 56, True, MUTED)
        self.letter_label.pack(pady=(4, 0))
        self.score_label = self.label(card, "", 18, True)
        self.score_label.pack()
        self.status_label = ctk.CTkLabel(card, text="Belum ada nilai", corner_radius=12,
                                         fg_color=INPUT[0], text_color=MUTED[0], height=26,
                                         font=self.app.font(12, True))
        self.status_label.pack(pady=(8, 8), ipadx=8)
        self.bar = ctk.CTkProgressBar(card, height=8, fg_color=BORDER[0], progress_color=PRIMARY)
        self.bar.set(0)
        self.bar.pack(fill="x", padx=22)
        self.detail = self.label(card, "", 11, color=MUTED)
        self.detail.pack(pady=(8, 16))
        self.letter_color = MUTED[0]

    def read(self):
        """Baca isian; tandai kolom yang salah. Kembalikan (nilai, pesan_kesalahan)."""
        values, error = {}, None
        for key, label in COMPONENTS:
            entry = self.inputs[key]
            text = entry.get().strip()
            entry.mark_error(False)
            if not text:
                values[key] = None
                continue
            try:
                values[key] = round(parse_number(text, label, 0, 100), 2)
            except ValueError as problem:
                entry.mark_error(True)
                error = error or str(problem)
        return values, error

    def preview(self):
        if not self.inputs:
            return
        values, error = self.read()
        if error:
            self.message.configure(text=error, text_color=DANGER)
            self.render_preview(None)
            return
        self.message.configure(text="Isi nilai 0 - 100. Nilai huruf, bobot, dan status mengikuti Nilai Akhir.",
                               text_color=MUTED)
        self.render_preview(values["final"])

    def render_preview(self, score):
        if score is None:
            self.roll_to(None)
            self.letter_label.configure(text="-")
            self.paint_letter(MUTED[0])
            self.status_label.configure(text="Belum ada nilai", fg_color=INPUT[0], text_color=MUTED[0])
            self.detail.configure(text="Isi Nilai Akhir untuk melihat pratinjau.")
            return
        letter, point = self.app.grades.letter(score)
        status = self.app.grades.status(score)
        color = SUCCESS if status == "Lulus" else DANGER
        self.letter_label.configure(text=letter)
        self.paint_letter(ChartManager.score_color(score))
        self.status_label.configure(text=status, fg_color=mix(CARD[0], color, 0.16), text_color=color)
        course = self.app.courses.get(self.selected) if self.selected else None
        mutu = f"  ·  Mutu {point * course['sks']:.2f}" if course else ""
        self.detail.configure(text=f"Bobot {point:.2f}{mutu}")
        self.roll_to(score)

    def paint_letter(self, color):
        """Warna huruf berpindah halus ke warna baru."""
        start, goal = self.letter_color, color
        self.letter_color = goal
        tween(self.letter_label, 0.35, lambda t: self.letter_label.configure(
            text_color=mix(start, goal, t)))

    def roll_to(self, score):
        """Angka dan batang pratinjau bergulir ke nilai yang baru dihitung."""
        if self.stop_roll:
            self.stop_roll()
        start = self.shown
        goal = 0.0 if score is None else score

        def update(t):
            value = start + (goal - start) * t
            self.shown = value
            self.score_label.configure(text="" if score is None else fmt(value))
            self.bar.set(value / 100)
        self.stop_roll = tween(self.score_label, 0.5, update)

    # ---------- tabel ----------
    def fill(self):
        for child in self.holder.winfo_children():
            child.destroy()
        year, semester = self.year.get(), self.semester.get()
        courses = self.app.courses.all(None if year == "Semua Tahun" else year,
                                       None if semester == "Semua Semester" else semester,
                                       self.search.get())
        if self.app.combined and year == "Semua Tahun" and semester == "Semua Semester":
            courses = self.app.selected_courses(self.search.get())
        rows = []
        for number, course in enumerate(courses, 1):
            values = self.app.grades.table_row(number, course)
            rows.append((course["id"], [fmt(v) if v is None or isinstance(v, float) else v
                                        for v in values]))
        columns, widths = list(TABLE_COLUMNS), [40, 230, 50, 70, 70, 105, 105, 60, 110]
        if self.app.combined or "Semua" in year + semester:  # lebih dari satu semester
            columns.insert(1, "Semester")
            widths.insert(1, 200)
            for (_, values), course in zip(rows, courses):
                values.insert(1, period_label((course["year"], course["semester"])))
        self.tree = self.table(self.holder, columns, rows, widths, on_double=self.edit)

    def reset(self):
        self.year.set("Semua Tahun")
        self.semester.set("Semua Semester")
        self.search.delete(0, "end")
        self.fill()

    def clear(self):
        for entry in self.inputs.values():
            entry.set("")
            entry.mark_error(False)
        self.preview()

    def choose(self, label):
        self.load(self.choices[label])

    def load(self, course_id):
        self.selected = course_id
        course = self.app.courses.get(course_id)
        if self.inputs:
            for key, entry in self.inputs.items():
                entry.set(fmt(course[key]) if course[key] is not None else "")
            self.course_name.configure(text=course["name"])
            self.fill_sks(course["sks"])
        self.preview()

    def fill_sks(self, sks):
        """SKS terisi otomatis dengan angka yang bergulir."""
        field = self.sks.entry
        field.configure(state="normal")

        def update(t):
            field.configure(state="normal")
            field.delete(0, "end")
            field.insert(0, str(round(sks * t)) if t < 1 else str(sks))
            self.sks.settle()
            field.configure(state="disabled")
        tween(self.sks, 0.5, update)

    def save(self):
        if not self.selected:
            self.app.toast("Pilih mata kuliah terlebih dahulu.", WARNING)
            return
        values, error = self.read()
        if error:
            self.app.toast(error, DANGER)
            return
        raw = {key: widget.get() for key, widget in self.inputs.items()}
        if self.app.run(lambda: self.app.courses.set_grades(self.selected, raw)):
            self.app.toast("Nilai berhasil disimpan.")
            self.fill()
            self.celebrate()

    def celebrate(self):
        """Centang sukses sesaat, lalu halaman meluncur ke tabel dan baris baru menyala."""
        self.success = SuccessCheck(self.form_card, "Tersimpan!", self.app.font(15, True),
                                    background=CARD[0], text_color=TEXT[0])
        self.success.place(x=0, y=0, relwidth=1, relheight=1)
        self.success.canvas.pack_configure(pady=(40, 8))
        self.success.lift()
        saved = self.selected

        def finish():
            if self.success.winfo_exists():
                self.success.destroy()
            self.scroll_to_table(saved)
        self.after(950, finish)

    def scroll_to_table(self, item):
        canvas = self._parent_canvas
        self.update_idletasks()
        total = max(1, self.winfo_height())
        goal = min(1.0, max(0.0, (self.listing.winfo_y() - 12) / total))
        start = canvas.yview()[0]

        def update(t):
            canvas.yview_moveto(start + (goal - start) * t)
        tween(self, 0.7, update, done=lambda: self.tree.winfo_exists() and self.tree.flash(item))

    def edit(self, item=None):
        item = item or next(iter(self.tree.selection()), None)
        if not item:
            self.app.toast("Pilih satu baris di tabel.", WARNING)
            return
        course = self.app.courses.get(item)
        label = next((k for k, v in self.choices.items() if v == item),
                     f"{course['name']} ({period_label((course['year'], course['semester']))})")
        if self.picker:
            self.picker.set(label)
        self.load(item)
        start = self._parent_canvas.yview()[0]
        tween(self, 0.5, lambda t: self._parent_canvas.yview_moveto(start * (1 - t)))

    def delete(self):
        item = next(iter(self.tree.selection()), None)
        if not item:
            self.app.toast("Pilih satu baris di tabel.", WARNING)
        elif self.app.confirm_delete(item):
            self.app.refresh()


class ChartsPage(Page):
    title = "Grafik Nilai"
    grid_background = True

    def build(self):
        periods = self.app.students.periods()
        if not periods:
            self.empty("Belum ada data. Tambahkan semester dan nilai terlebih dahulu.", "Tambah Semester",
                       "Akun & Semester")
            return
        self.periods = {period_label(p): p for p in periods}
        choices = list(self.periods) + [COMBINED]
        selected = COMBINED if self.app.combined else self.app.chart_period
        if selected not in choices or (selected == COMBINED and not self.app.combined):
            selected = period_label(self.app.students.active_period())
        card = self.card()
        tools = self.row_of(card)
        self.kind = self.menu(tools, ["Diagram Garis", "Diagram Batang Horizontal",
                                      "Diagram Donut", "Diagram Area"],
                              lambda _: self.draw(), 230, self.app.chart_kind)
        self.period = self.menu(tools, choices, lambda _: self.draw(), 260, selected)
        self.kind.pack(side="left", padx=8, pady=6)
        self.period.pack(side="left", padx=8)

        # daftar centang semester, hanya tampil pada mode gabungan
        self.picker = self.card("Pilih semester yang digabungkan")
        grid = self.row_of(self.picker)
        self.checks = {}
        for index, label in enumerate(self.periods):
            check = AnimatedCheckBox(grid, label, self.app.font(13), self.toggle)
            if label not in self.app.chart_excluded:
                check.select()
            check.grid(row=index // 3, column=index % 3, sticky="w", padx=10, pady=5)
            self.checks[label] = check
        self.holder = self.add(ctk.CTkFrame(self, fg_color="transparent"), padx=0, pady=0)
        self.draw()

    def toggle(self):
        self.app.chart_excluded = {label for label, check in self.checks.items()
                                   if not check.get()}
        self.draw()

    def panel(self, title=""):
        frame = self.panel_frame(self.holder)
        frame.pack(fill="x", padx=20, pady=8)
        if title:
            self.label(frame, title, 15, True).pack(anchor="w", padx=16, pady=(12, 4))
        return frame

    def graded(self, period):
        rows = map(self.app.grades.evaluate, self.app.courses.all(*period))
        return [r for r in rows if r["final"] is not None]

    def plot(self, parent, labels, values, title):
        if self.kind.get() in ("Diagram Garis", "Diagram Area"):
            draw = (self.app.charts.area if self.kind.get() == "Diagram Area"
                    else self.app.charts.line)
            draw(parent, labels, values, title, height=440, zoomable=True)
        else:
            self.app.charts.horizontal_bar(parent, labels, values, title, zoomable=True)

    def draw(self):
        self.app.chart_kind = self.kind.get()
        self.app.chart_period = self.period.get()
        self.app.combined = self.period.get() == COMBINED
        self.app.update_header()
        for child in self.holder.winfo_children():
            child.destroy()
        if self.period.get() == COMBINED:
            self.picker.grid()
            self.draw_combined()
            return
        self.picker.grid_remove()
        period = self.periods[self.period.get()]
        rows = self.graded(period)
        panel = self.panel()
        if not rows:
            self.label(panel, "Belum ada nilai lengkap pada periode ini.",
                       color=MUTED).pack(pady=40)
            return
        if self.kind.get() == "Diagram Donut":
            self.app.charts.donut(panel, [r["letter"] for r in rows],
                                  f"Sebaran Nilai Huruf · {period_label(period)}")
            return
        prefix = ("Peringkat Nilai" if self.kind.get() == "Diagram Batang Horizontal"
                  else "Perkembangan Nilai")
        self.plot(panel, [r["name"] for r in rows], [r["final"] for r in rows],
                  f"{prefix} · {period_label(period)}")

    def draw_combined(self):
        chosen = [p for label, p in self.periods.items() if self.checks[label].get()]
        if not chosen:
            self.label(self.panel(), "Centang minimal satu semester.",
                       color=MUTED).pack(pady=40)
            return
        courses = [c for p in chosen for c in self.app.courses.all(*p)]
        total = self.app.grades.summary(courses)
        ips = "-" if total["ips"] is None else f"{total['ips']:.2f}"

        summary = self.panel("Ringkasan Gabungan dan Perbandingan")
        self.label(summary, f"{len(chosen)} semester  ·  {total['count']} mata kuliah  ·  "
                            f"{total['sks']} SKS  ·  Rata-rata {fmt(total['average'])}  ·  "
                            f"IPK {ips}", 14, True, SECONDARY,
                   wraplength=900, justify="left").pack(anchor="w", padx=16)
        rows, labels, averages = [], [], []
        previous = None
        running = self.app.grades.cumulative([self.app.courses.all(*p) for p in chosen])
        for index, (period, ipk) in enumerate(zip(chosen, running)):
            s = self.app.grades.summary(self.app.courses.all(*period))
            change = "-"
            if s["ips"] is not None:
                if previous is not None:
                    change = f"{round(ipk, 2) - round(previous, 2):+.2f}"
                previous = ipk
                labels.append(f"{period[0]}\n{period[1]}")
                averages.append(round(s["average"], 2))
            rows.append((str(index), [period_label(period), s["count"], s["sks"],
                                      fmt(s["average"]),
                                      "-" if s["ips"] is None else f"{s['ips']:.2f}",
                                      "-" if ipk is None else f"{ipk:.2f}", change]))
        self.table(summary, ["Semester", "Mata Kuliah", "SKS", "Rata-rata", "IPS", "IPK",
                             "Perubahan IPK"], rows, [230, 100, 60, 90, 65, 65, 120],
                   height=min(8, max(3, len(rows))))
        if not averages:
            self.label(self.panel(), "Belum ada nilai pada semester yang dipilih.",
                       color=MUTED).pack(pady=40)
            return
        if self.kind.get() == "Diagram Donut":
            letters = [r["letter"] for p in chosen for r in self.graded(p)]
            self.app.charts.donut(self.panel(), letters, "Sebaran Nilai Huruf Gabungan")
            return
        self.plot(self.panel(), labels, averages, "Perbandingan Rata-rata Nilai per Semester")

        names, scores = [], []
        for period in chosen:
            for row in self.graded(period):
                names.append(f"{row['name']}\n{period[0]} {period[1]}")
                scores.append(row["final"])
        self.plot(self.panel(), names, scores, "Seluruh Mata Kuliah Gabungan")


class HistoryPage(Page):
    title = "Riwayat Akademik"

    def build(self):
        app = self.app
        periods = app.students.periods()
        if not periods:
            self.empty("Riwayat akademik masih kosong.", "Tambah Semester", "Akun & Semester")
            return
        rows, labels, values = [], [], []
        previous = None
        running = app.grades.cumulative([app.courses.all(*p) for p in periods])
        for index, (period, ipk) in enumerate(zip(periods, running)):
            s = app.grades.summary(app.courses.all(*period))
            change = "-"
            if s["ips"] is not None:
                if previous is not None:
                    change = f"{round(ipk, 2) - round(previous, 2):+.2f}"
                previous = ipk
                labels.append(f"{period[0]}\n{period[1]}")
                values.append(ipk)
            rows.append((str(index), [period[0], period[1], s["count"], s["sks"],
                                      fmt(s["average"]),
                                      "-" if s["ips"] is None else f"{s['ips']:.2f}",
                                      "-" if ipk is None else f"{ipk:.2f}", change]))
        overall = app.grades.summary(app.courses.all())
        self.stats([
            ("Jumlah Semester", str(len(periods)), PRIMARY),
            ("Total SKS", str(overall["sks"]), SECONDARY),
            ("IPK", "-" if overall["ips"] is None else f"{overall['ips']:.2f}", SUCCESS),
        ], columns=3)
        card = self.card("Ringkasan per Semester")
        self.table(card, ["Tahun Akademik", "Semester", "Mata Kuliah", "Total SKS",
                          "Rata-rata", "IPS", "IPK", "Perubahan IPK"], rows,
                   [120, 140, 90, 80, 80, 60, 60, 110], height=6)

        chart = self.card("Perkembangan IPK Antarsemester")
        if values:
            app.charts.area(chart, labels, values, "IPK kumulatif", ylabel="IPK",
                            top=max(4, max(values)), height=340)
        else:
            self.label(chart, "Belum ada IPK yang dapat ditampilkan.",
                       color=MUTED).pack(pady=20)

        everything = self.card("Seluruh Riwayat Mata Kuliah")
        ordered = sorted(app.courses.all(), key=lambda c: (
            period_key((c["year"], c["semester"])), c["name"]))
        history = []
        for course in ordered:
            r = app.grades.evaluate(course)
            history.append((r["id"], [r["year"], r["semester"], r["name"], r["sks"],
                                      fmt(r["final"]), r["letter"], r["status"]]))
        self.table(everything, ["Tahun", "Semester", "Nama Mata Kuliah", "SKS",
                                "Nilai", "Huruf", "Status"], history,
                   [90, 130, 260, 50, 60, 60, 110])


class SettingsPage(Page):
    title = "Pengaturan"

    def build(self):
        settings = self.app.store.settings
        appearance = self.card("Tampilan")
        row = self.row_of(appearance)
        self.menu(row, ["Dark", "Light"], self.app.set_theme, value=settings["theme"]).pack(
            side="left", padx=8)

        scale = self.card("Konversi Nilai")
        grid = self.row_of(scale)
        for column, text in enumerate(["Huruf", "Batas Minimum", "Bobot IPK"]):
            self.label(grid, text, 12, True, MUTED).grid(row=0, column=column, padx=14)
        self.scale = {}
        for index, letter in enumerate(LETTERS, 1):
            self.label(grid, letter, 14, True).grid(row=index, column=0, padx=14)
            minimum = self.entry(grid, fmt(settings["scale"][letter][0]), 110)
            point = self.entry(grid, f"{settings['scale'][letter][1]:.2f}", 110)
            minimum.grid(row=index, column=1, padx=8, pady=2)
            point.grid(row=index, column=2, padx=8, pady=2)
            self.scale[letter] = (minimum, point)

        other = self.card("Kelulusan dan Target")
        form = self.row_of(other)
        self.pass_score = self.field(form, 0, 0, "Nilai minimum lulus", self.entry(
            form, fmt(settings["pass_score"]), 120))
        self.target = self.field(form, 0, 1, "Target IPS", self.entry(
            form, f"{settings['target_ips']:.2f}", 120))
        self.label(other, "Perubahan aturan berlaku untuk seluruh semester, termasuk riwayat.",
                   12, color=WARNING).pack(anchor="w", padx=20, pady=(0, 10))
        actions = self.add(ctk.CTkFrame(self, fg_color="transparent"))
        self.button(actions, "Simpan Pengaturan", self.save, width=180).pack(side="left")
        self.button(actions, "Kembalikan Default", self.defaults, NEUTRAL, NEUTRAL_HOVER,
                    180).pack(side="left", padx=10)

        backup = self.card("Backup dan Restore Data")
        row = self.row_of(backup)
        self.button(row, "Backup Data", self.backup).pack(side="left",
                                                                                padx=8)
        self.button(row, "Restore Data", self.restore, NEUTRAL, NEUTRAL_HOVER).pack(side="left",
                                                                                padx=8)
        location = (str(self.app.store.path) if self.app.store.persist
                    else "memori saja (hilang saat aplikasi ditutup)")
        self.label(backup, f"Lokasi data: {location}", 11, color=MUTED,
                   wraplength=700).pack(anchor="w", padx=20, pady=(0, 10))

    def save(self):
        def change():
            scale = {letter: [parse_number(a.get(), f"Batas {letter}", 0, 100),
                              parse_number(b.get(), f"Bobot {letter}", 0, 4)]
                     for letter, (a, b) in self.scale.items()}
            self.app.grades.save_settings(
                scale,
                parse_number(self.pass_score.get(), "Nilai minimum lulus", 0, 100),
                parse_number(self.target.get(), "Target IPS", 0, 4))
        if self.app.run(change):
            self.app.refresh("Pengaturan berhasil disimpan.")

    def defaults(self):
        if not messagebox.askyesno("Konfirmasi", "Kembalikan aturan penilaian ke default?",
                                   parent=self.app):
            return
        d = copy.deepcopy(DEFAULT_SETTINGS)
        if self.app.run(lambda: self.app.grades.save_settings(
                d["scale"], d["pass_score"], d["target_ips"])):
            self.app.refresh("Pengaturan default dipulihkan.")

    def backup(self):
        name = f"backup_nilai_{datetime.now():%Y%m%d}.json"
        path = filedialog.asksaveasfilename(parent=self.app, defaultextension=".json",
                                            initialfile=name, filetypes=[("JSON", "*.json")])
        if path and self.app.run(lambda: self.app.store.write_file(path)):
            self.app.toast("Backup berhasil dibuat.")

    def restore(self):
        path = filedialog.askopenfilename(parent=self.app, filetypes=[("JSON", "*.json")])
        if not path or not messagebox.askyesno(
                "Konfirmasi", "Seluruh data saat ini akan diganti. Lanjutkan?",
                parent=self.app):
            return
        if self.app.run(lambda: self.app.store.restore(path)):
            ctk.set_appearance_mode(self.app.store.settings["theme"])
            self.app.refresh("Data berhasil dipulihkan.")


# ============================================================
# LAYAR LOGIN
# ============================================================
# ============================================================
# KOMPONEN FORM MODERN (label melayang, ripple, kekuatan sandi, dll.)
# ============================================================
def run_async(widget, work, done, minimum=0.7):
    """Jalankan pekerjaan berat di thread lain agar animasi tetap mulus.

    done(status, nilai) dipanggil di thread utama; status: ok / error / fail.
    """
    box = {}

    def target():
        try:
            box["value"] = ("ok", work())
        except ValueError as error:
            box["value"] = ("error", str(error))
        except Exception as error:  # kesalahan tak terduga tetap dilaporkan
            box["value"] = ("fail", f"{type(error).__name__}: {error}")

    threading.Thread(target=target, daemon=True).start()
    began = time.perf_counter()

    def poll():
        if not widget.winfo_exists():
            return
        if "value" in box and time.perf_counter() - began >= minimum:
            done(*box["value"])
        else:
            widget.after(40, poll)
    poll()


def shake(widget, amount=9):
    """Getarkan widget ke kiri-kanan (dipakai saat isian salah)."""
    info = widget.place_info()
    if not info:
        return
    base = float(info.get("x", 0) or 0)

    def update(t):
        widget.place_configure(x=base + amount * math.sin(t * 6 * math.pi) * (1 - t))
    tween(widget, 0.45, update, done=lambda: widget.place_configure(x=base))


def password_strength(password):
    """Kembalikan (tingkat 0-4, keterangan, warna)."""
    if not password:
        return 0, "Gunakan minimal 6 karakter", MUTED
    score = (len(password) >= 6) + (len(password) >= 10) + (
        bool(re.search("[a-z]", password)) and bool(re.search("[A-Z]", password))) + bool(
        re.search(r"\d", password)) + bool(re.search(r"[^A-Za-z0-9]", password))
    if len(password) < 6:
        return 1, "Terlalu pendek", DANGER
    if score <= 2:
        return 2, "Cukup", WARNING
    if score == 3:
        return 3, "Kuat", SECONDARY
    return 4, "Sangat kuat", SUCCESS


class FloatingEntry(ctk.CTkFrame):
    """Isian dengan label yang naik dan mengecil saat difokuskan atau terisi."""
    HEIGHT = 54

    def __init__(self, master, label, app, secret=False, command=None, light=False,
                 readonly=False):
        super().__init__(master, height=self.HEIGHT, corner_radius=12,
                         fg_color=resolve(INPUT, light), border_width=1,
                         border_color=resolve(BORDER, light))
        self.light = light
        self.big, self.small = app.font(13), app.font(10)
        self.raised = 0.0
        self.stop = None
        self.focused = False
        self.error = False
        self.entry = ctk.CTkEntry(self, fg_color="transparent", border_width=0,
                                  text_color=resolve(TEXT, light), font=app.font(13), height=26,
                                  show="•" if secret else "")
        self.entry.place(x=8, y=21, relwidth=0.94)
        self.label = ctk.CTkLabel(self, text=label, text_color=resolve(MUTED, light), font=self.big,
                                  anchor="w", fg_color="transparent", height=20)
        self.label.place(x=16, y=15)
        self.label.bind("<Button-1>", lambda _: self.entry.focus_set())
        self.entry.bind("<FocusIn>", lambda _: self.focus_changed(True), add="+")
        self.entry.bind("<FocusOut>", lambda _: self.focus_changed(False), add="+")
        self.entry.bind("<KeyRelease>", self.typed, add="+")
        if command:
            self.entry.bind("<Return>", lambda _: command(), add="+")

    def get(self):
        return self.entry.get()

    def set(self, text):
        self.entry.delete(0, "end")
        self.entry.insert(0, text)
        self.settle()

    def focus_set(self):
        self.entry.focus_set()

    def show_text(self, visible):
        self.entry.configure(show="" if visible else "•")

    def on_key(self, command):
        self.entry.bind("<KeyRelease>", lambda e: command(), add="+")

    def typed(self, _event=None):
        if self.error:
            self.mark_error(False)

    def mark_error(self, flag=True):
        self.error = flag
        self.paint()

    def focus_changed(self, flag):
        self.focused = flag
        self.settle()

    def paint(self):
        if self.error:
            border = DANGER
        else:
            border = PRIMARY if self.focused else resolve(BORDER, self.light)
        self.configure(border_color=border)
        tone = PRIMARY if self.focused else resolve(MUTED, self.light)
        if self.error:
            tone = DANGER
        self.label.configure(text_color=tone)

    def settle(self):
        self.paint()
        target = 1.0 if (self.focused or self.entry.get()) else 0.0
        if target == self.raised:
            return
        if self.stop:
            self.stop()
        start = self.raised

        def update(t):
            self.raised = start + (target - start) * t
            self.label.place_configure(y=round(15 - 11 * self.raised))
            self.label.configure(font=self.small if self.raised > 0.5 else self.big)
        self.stop = tween(self, 0.22, update, done=lambda: setattr(self, "raised", target))


class RippleButton(AnimatedButton):
    """Tombol dengan riak cahaya yang menyebar dari titik klik."""

    def press(self, event=None):
        super().press(event)
        if event is None or str(self.cget("state")) == "disabled":
            return
        scale = self._get_widget_scaling()
        width, height = self.winfo_width(), self.winfo_height()
        if width < 40:
            return
        pad = 12
        pill = max(8, height - 4)
        cx = min(max(event.x_root - self.winfo_rootx(), pill / 2 + pad), width - pill / 2 - pad)
        wave = ctk.CTkFrame(self, width=pill / scale, height=pill / scale,
                            corner_radius=pill / scale / 2, fg_color=self.base)
        wave.place(x=cx - pill / 2, y=2)
        for part in (getattr(self, "_text_label", None), getattr(self, "_image_label", None)):
            if part is not None:
                part.lift()
        base = mode_color(self.base)
        light = mix(base, "#FFFFFF", 0.38)

        def update(t):
            left = cx - pill / 2 + (pad - (cx - pill / 2)) * t
            right = cx + pill / 2 + ((width - pad) - (cx + pill / 2)) * t
            wave.place_configure(x=left)
            wave.configure(width=max(pill, right - left) / scale)
            wave.configure(fg_color=mix(light, base, t ** 1.4))
        tween(self, 0.5, update, done=wave.destroy)


class Spinner(tk.Canvas):
    """Lingkaran berputar untuk keadaan memuat."""

    def __init__(self, master, size=22, color="#FFFFFF", background="#2563EB"):
        pixels = round(size * master._get_widget_scaling())
        super().__init__(master, width=pixels, height=pixels, highlightthickness=0,
                         bg=background)
        self.pixels, self.color, self.angle = pixels, color, 0
        self.spin()

    def spin(self):
        if not self.winfo_exists():
            return
        self.delete("all")
        pad = 3
        self.create_oval(pad, pad, self.pixels - pad, self.pixels - pad,
                         outline=mix(self["bg"], self.color, 0.25), width=3)
        self.create_arc(pad, pad, self.pixels - pad, self.pixels - pad, start=self.angle,
                        extent=95, style="arc", outline=self.color, width=3)
        self.angle = (self.angle - 17) % 360
        self.after(24, self.spin)


class StrengthMeter(ctk.CTkFrame):
    """Empat segmen yang terisi sesuai kekuatan kata sandi."""

    def __init__(self, master, app):
        super().__init__(master, fg_color="transparent")
        self.level, self.color = 0, mode_color(BORDER)
        self.segments = []
        row = ctk.CTkFrame(self, fg_color="transparent")
        row.pack(fill="x", pady=(4, 2))
        for index in range(4):
            segment = ctk.CTkFrame(row, height=6, corner_radius=3, fg_color=BORDER)
            segment.pack(side="left", fill="x", expand=True, padx=(0 if index == 0 else 4, 0))
            self.segments.append(segment)
        self.text = ctk.CTkLabel(self, text="", text_color=MUTED, font=app.font(11),
                                 anchor="w", height=16)
        self.text.pack(fill="x")
        self.stop = None
        self.shown = [mode_color(BORDER)] * 4
        self.update_for("")

    def update_for(self, password):
        level, text, color = password_strength(password)
        self.text.configure(text=text, text_color=color)
        goal = [mode_color(color) if i < level else mode_color(BORDER) for i in range(4)]
        start = list(self.shown)
        if self.stop:
            self.stop()

        def update(t):
            self.shown = [mix(a, b, t) for a, b in zip(start, goal)]
            for segment, tone in zip(self.segments, self.shown):
                segment.configure(fg_color=tone)
        self.stop = tween(self, 0.3, update)


class SlideStack(ctk.CTkFrame):
    """Beberapa panel yang bergeser masuk-keluar (login <-> daftar, langkah daftar)."""

    def __init__(self, master, width, height):
        super().__init__(master, width=width, height=height, fg_color="transparent",
                         corner_radius=0)
        self.pack_propagate(False)
        self.grid_propagate(False)
        self.order, self.panels, self.current, self.stop = [], {}, None, None
        self.shown_callback = None

    def add(self, name, panel):
        self.order.append(name)
        self.panels[name] = panel
        if self.current is None:
            self.current = name
            panel.place(relx=0, y=0, relwidth=1, relheight=1)

    def go(self, name):
        if name == self.current or name not in self.panels:
            return
        if self.stop:
            self.stop()
            for key, panel in self.panels.items():
                if key != self.current:
                    panel.place_forget()
        direction = 1 if self.order.index(name) > self.order.index(self.current) else -1
        old, new = self.panels[self.current], self.panels[name]
        self.current = name
        new.place(relx=direction, y=0, relwidth=1, relheight=1)
        if self.shown_callback:
            self.shown_callback(name)

        def update(t):
            new.place_configure(relx=direction * (1 - t))
            old.place_configure(relx=-direction * t)

        def finish():
            if self.current == name:
                old.place_forget()
                new.place_configure(relx=0)
        self.stop = tween(self, 0.5, update, done=finish)


class StepBar(ctk.CTkFrame):
    """Indikator langkah pendaftaran dengan batang yang terisi halus."""

    def __init__(self, master, app, step, total=2):
        super().__init__(master, fg_color="transparent")
        ctk.CTkLabel(self, text=f"Langkah {step} dari {total}", text_color=MUTED,
                     font=app.font(11), anchor="w").pack(fill="x")
        self.track = ctk.CTkFrame(self, height=5, corner_radius=3, fg_color=BORDER)
        self.track.pack(fill="x", pady=(4, 0))
        self.fill = ctk.CTkFrame(self.track, height=5, corner_radius=3, fg_color=PRIMARY)
        self.target = (step - 1) / total
        self.fill.place(x=0, y=0, relwidth=self.target)

    def play(self):
        end = self.target + 0.5
        tween(self, 0.5, lambda t: self.fill.place_configure(
            relwidth=max(0.01, self.target + (end - self.target) * t)), delay=150)


# ============================================================
# LOGIN SCREEN (split screen + glassmorphism)
# ============================================================
class LoginScreen(ctk.CTkFrame):
    # (posisi x, posisi y, diameter, warna, fase) elemen yang melayang
    BUBBLES = [(0.10, 0.20, 110, "#FFFFFF", 0.0), (0.30, 0.78, 70, "#FFFFFF", 1.7),
               (0.92, 0.18, 90, VIOLET, 3.1), (0.95, 0.78, 130, SECONDARY, 4.4),
               (0.07, 0.58, 34, "#FFFFFF", 2.2), (0.55, 0.50, 28, PRIMARY, 5.3),
               (0.38, 0.12, 44, "#FFFFFF", 0.9), (0.60, 0.90, 52, VIOLET, 3.9)]
    FEATURES = [("Nilai dan IPK otomatis", "UTS, UAS, nilai akhir, IPS, dan IPK dihitung rapi."),
                ("Grafik interaktif", "Bandingkan semester dengan zoom yang halus."),
                ("Data tersimpan aman", "Kata sandi diamankan dengan PBKDF2-SHA256.")]
    MAX_FAILURES = 5
    LOCK_SECONDS = 30
    SPLIT = 0.46

    def __init__(self, app):
        super().__init__(app, fg_color=BG, corner_radius=0)
        self.app = app
        self.busy = False
        self.failures = 0
        self.locked_until = 0.0
        self.items = {}
        self.signup = {}
        self.scene = tk.Canvas(self, highlightthickness=0, bg=mode_color(BG))
        self.scene.place(x=0, y=0, relwidth=1, relheight=1)
        self.scene_size = None
        self.backdrop_item = self.scene.create_image(0, 0, anchor="nw")
        self.hero_items = self.build_hero()
        self.fade_hero(0)
        tween(self, 1.0, self.fade_hero, delay=350)
        self.floating = []
        for x, y, diameter, color, phase in self.BUBBLES:
            photo = ImageTk.PhotoImage(self.bubble(diameter, color), master=self.scene)
            item = self.scene.create_image(0, 0, image=photo)
            self.floating.append((item, photo, x, y, phase))
        self.scene.bind("<Configure>", self.paint_glow)
        self.build()
        self.began = time.perf_counter()
        self.float_elements()
        self.fade_in()

    # ---------- panel kiri (hero) ----------
    def build_hero(self):
        family = self.app.family
        items = {"title": self.scene.create_text(0, 0, anchor="w", fill="#FFFFFF",
                                                 font=(family, 26, "bold"), text="STUDENT GRADE\nMANAGEMENT\nSYSTEM"),
                 "tagline": self.scene.create_text(0, 0, anchor="nw", fill="#FFFFFF",
                                                   font=(family, 12),
                                                   text="Pantau nilai, IPS, dan IPK\ndalam satu tempat yang elegan.")}
        items["features"] = []
        for index, (title, text) in enumerate(self.FEATURES):
            dot = self.scene.create_oval(0, 0, 10, 10, fill="#FFFFFF", outline="")
            head = self.scene.create_text(0, 0, anchor="w", fill="#FFFFFF",
                                          font=(family, 12, "bold"), text=title)
            body = self.scene.create_text(0, 0, anchor="nw", fill="#FFFFFF",
                                          font=(family, 10), text=text)
            items["features"].append((dot, head, body))
        return items

    def fade_hero(self, t):
        self.hero_fade = t
        tint = mix(mode_color(PRIMARY), "#FFFFFF", t)
        soft = mix(mode_color(PRIMARY), "#E8EDFF", t)
        self.scene.itemconfigure(self.hero_items["title"], fill=tint)
        self.scene.itemconfigure(self.hero_items["tagline"], fill=soft)
        for dot, head, body in self.hero_items["features"]:
            self.scene.itemconfigure(dot, fill=tint)
            self.scene.itemconfigure(head, fill=tint)
            self.scene.itemconfigure(body, fill=soft)

    def layout_hero(self, width, height):
        left = width * 0.07
        self.scene.coords(self.hero_items["title"], left, height * 0.24)
        self.scene.coords(self.hero_items["tagline"], left, height * 0.24 + 70)
        y = height * 0.24 + 150
        for dot, head, body in self.hero_items["features"]:
            self.scene.coords(dot, left, y + 2, left + 10, y + 12)
            self.scene.coords(head, left + 24, y + 7)
            self.scene.coords(body, left + 24, y + 22)
            self.scene.itemconfigure(body, width=width * self.SPLIT - left - 40)
            y += 62

    @staticmethod
    def bubble(diameter, color):
        """Gelembung kaca tembus pandang."""
        big = diameter * 2
        rgb = tuple(int(color[i:i + 2], 16) for i in (1, 3, 5))
        image = Image.new("RGBA", (big, big), (0, 0, 0, 0))
        draw = ImageDraw.Draw(image)
        draw.ellipse((2, 2, big - 3, big - 3), fill=rgb + (40,), outline=rgb + (140,),
                     width=3)
        draw.arc((big * 0.18, big * 0.16, big * 0.82, big * 0.8), 190, 260,
                 fill=(255, 255, 255, 130), width=max(3, big // 40))
        return image.resize((diameter, diameter), Image.LANCZOS)

    def float_elements(self):
        if not self.winfo_exists():
            return
        now = time.perf_counter() - self.began
        width, height = self.scene.winfo_width(), self.scene.winfo_height()
        for item, _, x, y, phase in self.floating:
            self.scene.coords(item, width * x + 14 * math.sin(now * 0.6 + phase),
                              height * y + 22 * math.sin(now * 0.9 + phase * 1.3))
        self._root().after(33, self.float_elements)

    def fade_in(self):
        """Jendela memudar masuk."""
        self.app.attributes("-alpha", 0.0)
        tween(self, 0.6, lambda t: self.app.attributes("-alpha", t), delay=60)

    def paint_glow(self, event):
        """Latar: cahaya lembut di kanan dan panel gradien di kiri."""
        size = event.width, event.height
        if size == self.scene_size or min(size) < 50:
            return
        self.scene_size = size
        self.layout_hero(*size)
        small = size[0] // 6, size[1] // 6
        image = Image.new("RGB", small, mode_color(BG))
        draw = ImageDraw.Draw(image)
        for x, y, color in ((0.62, 0.16, PRIMARY), (0.98, 0.92, SECONDARY), (0.8, 0.05, VIOLET)):
            radius = small[1] * 0.3
            draw.ellipse((small[0] * x - radius, small[1] * y - radius,
                          small[0] * x + radius, small[1] * y + radius),
                         fill=mix(mode_color(BG), color, 0.38))
        image = image.filter(ImageFilter.GaussianBlur(small[1] * 0.1))
        split = int(small[0] * self.SPLIT)
        panel = Image.new("RGB", (split, small[1]))
        pixels = panel.load()
        start, middle, end = (tuple(int(c[i:i + 2], 16) for i in (1, 3, 5))
                              for c in ("#1D4ED8", "#6D4AE8", "#0891B2"))
        for x in range(split):
            for y in range(small[1]):
                p = (x / split * 0.55 + y / small[1] * 0.45)
                a, b, q = (start, middle, p * 2) if p < 0.5 else (middle, end, (p - 0.5) * 2)
                pixels[x, y] = tuple(round(u + (v - u) * q) for u, v in zip(a, b))
        glow = Image.new("RGB", (split, small[1]), (0, 0, 0))
        ImageDraw.Draw(glow).ellipse((split * 0.1, small[1] * 0.55, split * 1.1, small[1] * 1.4),
                                     fill=(70, 120, 255))
        glow = glow.filter(ImageFilter.GaussianBlur(small[1] * 0.12))
        panel = Image.blend(panel, Image.composite(glow, panel, glow.convert("L")), 0.5)
        image.paste(panel, (0, 0))
        self.glow_photo = ImageTk.PhotoImage(image.resize(size, Image.BILINEAR),
                                             master=self.scene)
        self.scene.itemconfigure(self.backdrop_item, image=self.glow_photo)
        self.scene.tag_lower(self.backdrop_item)

    # ---------- panel kanan (formulir kaca) ----------
    def row(self, panel, height, builder):
        slot = ctk.CTkFrame(panel, height=height, fg_color="transparent", corner_radius=0)
        slot.pack(fill="x", pady=2)
        slot.pack_propagate(False)
        widget = builder(slot)
        self.items.setdefault(panel, []).append((slot, widget, height))
        return widget

    def reveal(self, panel, stagger=True):
        """Isian muncul satu per satu dari bawah (staggered)."""
        for index, (slot, widget, height) in enumerate(self.items.get(panel, [])):
            if not stagger:
                widget.place(x=0, y=0, relwidth=1, relheight=1)
                continue

            def update(t, widget=widget, height=height):
                widget.place(x=0, y=round(28 * (1 - t)), relwidth=1, relheight=1)
            tween(slot, 0.45, update, delay=250 + index * 85)

    def label_row(self, panel, text, size, height, color=TEXT, bold=True):
        return self.row(panel, height, lambda slot: ctk.CTkLabel(
            slot, text=text, text_color=color, font=self.app.font(size, bold), anchor="w"))

    def message_row(self, panel):
        return self.row(panel, 20, lambda slot: ctk.CTkLabel(
            slot, text="", text_color=DANGER, font=self.app.font(11), anchor="w"))

    def button_row(self, panel, text, command, color=PRIMARY, hover=SECONDARY):
        return self.row(panel, 44, lambda slot: RippleButton(
            slot, text=text, corner_radius=12, fg_color=color, hover_color=hover,
            text_color="#FFFFFF", font=self.app.font(13, True), command=command))

    def link_row(self, panel, text, command):
        return self.row(panel, 30, lambda slot: AnimatedButton(
            slot, text=text, corner_radius=10, fg_color=CARD, hover_color=NEUTRAL,
            text_color=VIOLET, font=self.app.font(12), command=command))

    def build(self):
        app = self.app
        self.shell = shell = GradientCard(self)
        card = shell.body
        ctk.CTkLabel(card, text="STUDENT GRADE MANAGEMENT SYSTEM", text_color=VIOLET,
                     font=app.font(11, True)).pack(padx=30, pady=(18, 0))
        self.stack = SlideStack(card, 340, 376)
        self.stack.pack(padx=26, pady=(8, 20))
        self.stack.shown_callback = self.panel_shown
        self.build_login()
        self.build_step_one()
        self.build_step_two()
        shell.place(relx=0.5 + self.SPLIT / 2, rely=0.5, anchor="center")
        self.slide_up(shell)
        self.reveal(self.login_panel)
        self.after(500, lambda: self.winfo_exists() and self.login_name.focus_set())

    def new_panel(self, name):
        panel = ctk.CTkFrame(self.stack, fg_color="transparent", corner_radius=0)
        self.stack.add(name, panel)
        return panel

    def build_login(self):
        panel = self.login_panel = self.new_panel("login")
        self.label_row(panel, "Selamat datang", 20, 34)
        self.label_row(panel, "Masuk dengan akun kampus Anda", 12, 22, MUTED, False)
        submit = lambda: self.submit_login()
        self.login_name = self.row(panel, 54, lambda s: FloatingEntry(s, "Nama", self.app, command=submit))
        self.login_nim = self.row(panel, 54, lambda s: FloatingEntry(s, "NIM", self.app, command=submit))
        self.login_password = self.row(panel, 54, lambda s: FloatingEntry(
            s, "Kata sandi", self.app, secret=True, command=submit))
        self.login_reveal = self.row(panel, 26, lambda s: AnimatedCheckBox(
            s, "Tampilkan kata sandi", self.app.font(12),
            lambda: self.login_password.show_text(self.login_reveal.get())))
        self.login_message = self.message_row(panel)
        self.login_button = self.button_row(panel, "Masuk", submit)
        self.link_row(panel, "Belum punya akun? Daftar", lambda: self.go("step1"))

    def build_step_one(self):
        panel = self.step_one = self.new_panel("step1")
        self.label_row(panel, "Buat akun baru", 20, 34)
        self.row(panel, 30, lambda s: StepBar(s, self.app, 1))
        self.bar_one = self.items[panel][-1][1]
        self.label_row(panel, "Siapa nama Anda? Data ini dipakai untuk login dan logout.", 12, 22, MUTED, False)
        self.signup_name = self.row(panel, 54, lambda s: FloatingEntry(
            s, "Nama lengkap", self.app, command=self.next_step))
        self.signup_nim = self.row(panel, 54, lambda s: FloatingEntry(
            s, "NIM", self.app, command=self.next_step))
        self.step_message = self.message_row(panel)
        self.button_row(panel, "Lanjut", self.next_step)
        self.link_row(panel, "Sudah punya akun? Masuk", lambda: self.go("login"))
        self.reveal(panel, stagger=False)

    def build_step_two(self):
        panel = self.step_two = self.new_panel("step2")
        self.label_row(panel, "Atur kata sandi", 20, 34)
        self.row(panel, 30, lambda s: StepBar(s, self.app, 2))
        self.bar_two = self.items[panel][-1][1]
        self.signup_password = self.row(panel, 54, lambda s: FloatingEntry(
            s, "Kata sandi", self.app, secret=True, command=self.submit_signup))
        self.signup_password.on_key(lambda: self.meter.update_for(self.signup_password.get()))
        self.meter = self.row(panel, 40, lambda s: StrengthMeter(s, self.app))
        self.signup_confirm = self.row(panel, 54, lambda s: FloatingEntry(
            s, "Ulangi kata sandi", self.app, secret=True, command=self.submit_signup))
        self.signup_reveal = self.row(panel, 26, lambda s: AnimatedCheckBox(
            s, "Tampilkan kata sandi", self.app.font(12), self.toggle_signup_secret))
        self.signup_message = self.message_row(panel)
        pair = self.row(panel, 44, lambda s: ctk.CTkFrame(s, fg_color="transparent"))
        pair.grid_columnconfigure((0, 1), weight=1, uniform="pair")
        AnimatedButton(pair, text="Kembali", corner_radius=12, fg_color=NEUTRAL,
                       hover_color=NEUTRAL_HOVER, text_color=TEXT, font=self.app.font(13, True),
                       command=lambda: self.go("step1")).grid(row=0, column=0, sticky="nsew", padx=(0, 4))
        self.signup_button = RippleButton(
            pair, text="Daftar", corner_radius=12, fg_color=PRIMARY, hover_color=SECONDARY,
            text_color="#FFFFFF", font=self.app.font(13, True), command=self.submit_signup)
        self.signup_button.grid(row=0, column=1, sticky="nsew", padx=(4, 0))
        self.reveal(panel, stagger=False)

    def toggle_signup_secret(self):
        visible = self.signup_reveal.get()
        self.signup_password.show_text(visible)
        self.signup_confirm.show_text(visible)

    def slide_up(self, shell):
        """Kartu meluncur naik sambil memudar masuk."""
        def update(t):
            shell.place(relx=0.5 + self.SPLIT / 2, rely=0.5 + 0.1 * (1 - t), anchor="center")
        update(0)
        tween(shell, 0.6, update)

    def go(self, name):
        if self.busy:
            return
        for message in (self.login_message, self.step_message, self.signup_message):
            message.configure(text="")
        self.stack.go(name)

    def panel_shown(self, name):
        if name == "step1":
            self.bar_one.play()
            self.after(300, self.signup_name.focus_set)
        elif name == "step2":
            self.bar_two.play()
            self.after(300, self.signup_password.focus_set)
        else:
            self.after(300, self.login_name.focus_set)

    # ---------- keadaan sibuk ----------
    def lock_remaining(self):
        return max(0, math.ceil(self.locked_until - time.perf_counter()))

    def tick_lock(self):
        if not self.winfo_exists():
            return
        left = self.lock_remaining()
        if left:
            self.login_message.configure(text=f"Terlalu banyak percobaan. Coba lagi dalam {left} detik.")
            self.login_button.configure(state="disabled")
            self.after(500, self.tick_lock)
        else:
            self.failures = 0
            self.login_message.configure(text="")
            self.login_button.configure(state="normal")

    def begin_loading(self, button, label="Memeriksa..."):
        self.busy = True
        button.configure(text="   " + label, state="disabled")
        button.set_base(button.base)
        button.over = button.base
        spinner = Spinner(button, size=18, background=mode_color(button.base))
        spinner.place(relx=0.5, rely=0.5, x=-62, anchor="center")
        button.spinner = spinner

    def end_loading(self, button, text):
        self.busy = False
        spinner = getattr(button, "spinner", None)
        if spinner is not None:
            spinner.destroy()
        button.configure(text=text, state="normal")

    def fail(self, panel, message_label, entries, text):
        message_label.configure(text=text)
        for entry in entries:
            entry.mark_error(True)
        shake(panel)

    # ---------- masuk ----------
    def submit_login(self):
        if self.busy or self.lock_remaining():
            return
        name, nim, password = (self.login_name.get(), self.login_nim.get(),
                               self.login_password.get())
        fields = (self.login_name, self.login_nim, self.login_password)
        for entry in fields:
            entry.mark_error(False)
        self.login_message.configure(text="")
        empty = [e for e, value in zip(fields, (name, nim, password)) if not value.strip()]
        if empty:
            self.fail(self.login_panel, self.login_message, empty, "Lengkapi semua isian terlebih dahulu.")
            return
        self.begin_loading(self.login_button)
        run_async(self, lambda: self.app.accounts.login(name, nim, password),
                  lambda status, value: self.login_done(status, value, fields))

    def login_done(self, status, value, fields):
        self.end_loading(self.login_button, "Masuk")
        if status == "ok":
            self.failures = 0
            self.succeed(value, f"Selamat datang, {self.app.accounts.name_of(value)}!")
            return
        self.failures += 1
        text = value
        if self.failures >= self.MAX_FAILURES:
            self.locked_until = time.perf_counter() + self.LOCK_SECONDS
            self.tick_lock()
            text = ""
        self.fail(self.login_panel, self.login_message, fields, text or "Terlalu banyak percobaan.")
        if self.lock_remaining():
            self.tick_lock()

    # ---------- daftar bertahap ----------
    def next_step(self):
        if self.busy:
            return
        self.signup_name.mark_error(False)
        self.signup_nim.mark_error(False)
        try:
            self.app.accounts.check_identity(self.signup_name.get(), self.signup_nim.get())
        except ValueError as error:
            fields = [self.signup_nim] if "NIM" in str(error) else [self.signup_name]
            self.fail(self.step_one, self.step_message, fields, str(error))
            return
        self.step_message.configure(text="")
        self.go("step2")

    def submit_signup(self):
        if self.busy:
            return
        name, nim = self.signup_name.get(), self.signup_nim.get()
        password, confirm = self.signup_password.get(), self.signup_confirm.get()
        fields = (self.signup_password, self.signup_confirm)
        for entry in fields:
            entry.mark_error(False)
        self.signup_message.configure(text="")
        self.begin_loading(self.signup_button, "Membuat...")
        run_async(self, lambda: self.app.accounts.register(name, nim, password, confirm),
                  lambda status, value: self.signup_done(status, value, fields))

    def signup_done(self, status, value, fields):
        self.end_loading(self.signup_button, "Daftar")
        if status == "ok":
            self.succeed(value, "Akun berhasil dibuat!")
        else:
            self.fail(self.step_two, self.signup_message, fields, value)

    # ---------- berhasil ----------
    def succeed(self, nim, text):
        self.busy = True
        self.success = SuccessCheck(self.shell.body, text, self.app.font(15, True))
        self.success.place(x=0, y=0, relwidth=1, relheight=1)
        self.success.canvas.pack_configure(pady=(120, 8))
        self.after(1100, lambda: self.winfo_exists() and self.transition(nim))

    def transition(self, nim):
        """Tirai berwarna naik menutupi layar, lalu aplikasi muncul memudar."""
        curtain = tk.Frame(self, bg=mix(mode_color(PRIMARY), mode_color(VIOLET), 0.5))
        curtain.place(x=0, rely=1.0, relwidth=1, relheight=0.001, anchor="sw")
        curtain.lift()

        def update(t):
            curtain.place_configure(relheight=max(0.001, t))

        def finish():
            if not self.winfo_exists():
                return
            self.app.start_session(nim)
            if self.winfo_exists():  # sesi gagal dibuka: kembali ke form
                curtain.destroy()
                self.busy = False
                self.success.destroy()
            else:
                self.app.attributes("-alpha", 0.0)
                tween(self.app, 0.5, lambda t: self.app.attributes("-alpha", t))
        tween(self, 0.5, update, done=finish)


# ============================================================
# DIALOG LOGOUT (konfirmasi dua langkah)
# ============================================================
class LogoutDialog(ctk.CTkToplevel):
    def __init__(self, app):
        super().__init__(app, fg_color=BG)
        self.app = app
        self.busy = False
        self.title("Logout")
        self.resizable(False, False)
        self.transient(app)
        shell = GradientCard(self)
        shell.pack(padx=18, pady=18)
        self.card = card = shell.body
        self.stack = SlideStack(card, 340, 306)
        self.stack.pack(padx=26, pady=20)
        self.build_confirm()
        self.build_verify()
        self.bind("<Escape>", lambda _: self.destroy())
        self.stack.shown_callback = lambda name: name == "verify" and self.after(
            300, self.username.focus_set)
        self.attributes("-alpha", 0.0)
        self.after(80, self.appear)
        self.after(150, self.activate)  # tunggu jendela tampil sebelum dikunci

    def build_confirm(self):
        app = self.app
        panel = ctk.CTkFrame(self.stack, fg_color="transparent")
        self.stack.add("confirm", panel)
        size = round(84 * panel._get_widget_scaling())
        icon = tk.Canvas(panel, width=size, height=size, highlightthickness=0,
                         bg=mode_color(CARD))
        icon.pack(pady=(14, 8))
        self.icon, self.icon_size = icon, size
        tween(icon, 0.7, self.draw_icon, delay=150)
        ctk.CTkLabel(panel, text="Keluar dari akun?", text_color=TEXT,
                     font=app.font(18, True)).pack()
        ctk.CTkLabel(panel, text=f"{self.app.students.username}  |  NIM {self.app.nim}",
                     text_color=VIOLET, font=app.font(12, True)).pack(pady=(6, 2))
        ctk.CTkLabel(panel, text="Untuk keamanan, Anda perlu memasukkan kembali\n"
                     "nama, NIM, dan kata sandi.", text_color=MUTED,
                     font=app.font(12)).pack(pady=(0, 18))
        row = ctk.CTkFrame(panel, fg_color="transparent")
        row.pack(fill="x")
        row.grid_columnconfigure((0, 1), weight=1, uniform="pair")
        AnimatedButton(row, text="Batal", height=40, corner_radius=12, fg_color=NEUTRAL,
                       hover_color=NEUTRAL_HOVER, text_color=TEXT, font=app.font(13, True),
                       command=self.destroy).grid(row=0, column=0, sticky="ew", padx=(0, 4))
        RippleButton(row, text="Lanjutkan", height=40, corner_radius=12, fg_color=DANGER,
                     hover_color=DANGER_HOVER, text_color="#FFFFFF", font=app.font(13, True),
                     command=lambda: self.stack.go("verify")).grid(row=0, column=1, sticky="ew",
                                                                  padx=(4, 0))

    def draw_icon(self, t):
        c, size = self.icon, self.icon_size
        c.delete("all")
        pad = size * 0.08
        radius = (size - 2 * pad) / 2 * (0.6 + 0.4 * t)
        mid = size / 2
        c.create_oval(mid - radius, mid - radius, mid + radius, mid + radius,
                      outline=mode_color(WARNING), width=max(3, size // 24))
        if t > 0.5:
            c.create_line(mid, size * 0.28, mid, size * 0.58, fill=mode_color(WARNING),
                          width=max(4, size // 16), capstyle="round")
            c.create_oval(mid - size * 0.04, size * 0.68, mid + size * 0.04, size * 0.76,
                          fill=mode_color(WARNING), outline="")

    def build_verify(self):
        app = self.app
        panel = ctk.CTkFrame(self.stack, fg_color="transparent")
        self.stack.add("verify", panel)
        ctk.CTkLabel(panel, text="Verifikasi akun", text_color=TEXT, anchor="w",
                     font=app.font(18, True)).pack(fill="x", pady=(0, 2))
        ctk.CTkLabel(panel, text="Masukkan data akun untuk logout", text_color=MUTED,
                     anchor="w", font=app.font(12)).pack(fill="x", pady=(0, 10))
        submit = self.submit
        self.username = FloatingEntry(panel, "Nama", app, command=submit)
        self.nim = FloatingEntry(panel, "NIM", app, command=submit)
        self.password = FloatingEntry(panel, "Kata sandi", app, secret=True, command=submit)
        for widget in (self.username, self.nim, self.password):
            widget.pack(fill="x", pady=3)
        self.message = ctk.CTkLabel(panel, text="", text_color=DANGER, font=app.font(11),
                                    anchor="w", height=20)
        self.message.pack(fill="x", pady=(2, 4))
        row = ctk.CTkFrame(panel, fg_color="transparent")
        row.pack(fill="x")
        row.grid_columnconfigure((0, 1), weight=1, uniform="pair")
        AnimatedButton(row, text="Kembali", height=40, corner_radius=12, fg_color=NEUTRAL,
                       hover_color=NEUTRAL_HOVER, text_color=TEXT, font=app.font(13, True),
                       command=lambda: self.stack.go("confirm")).grid(row=0, column=0, sticky="ew",
                                                                      padx=(0, 4))
        self.button = RippleButton(row, text="Logout", height=40, corner_radius=12,
                                   fg_color=DANGER, hover_color=DANGER_HOVER,
                                   text_color="#FFFFFF", font=app.font(13, True),
                                   command=submit)
        self.button.grid(row=0, column=1, sticky="ew", padx=(4, 0))

    def appear(self):
        """Muncul di tengah aplikasi dengan pudar dan luncur naik."""
        if not self.winfo_exists():
            return
        self.update_idletasks()
        x = self.app.winfo_rootx() + (self.app.winfo_width() - self.winfo_reqwidth()) // 2
        y = self.app.winfo_rooty() + (self.app.winfo_height() - self.winfo_reqheight()) // 2

        def update(t):
            self.geometry(f"+{max(0, x)}+{max(0, y + round(40 * (1 - t)))}")
            self.attributes("-alpha", t)
        update(0)
        tween(self, 0.35, update)

    def activate(self):
        if self.winfo_exists():
            try:
                self.grab_set()
            except TclError:
                self.after(100, self.activate)

    def submit(self):
        if self.busy or self.stack.current != "verify":
            return
        name, nim, password = self.username.get(), self.nim.get(), self.password.get()
        for entry in (self.username, self.nim, self.password):
            entry.mark_error(False)
        self.message.configure(text="")
        self.busy = True
        self.button.configure(text="   Memeriksa...", state="disabled")
        self.button.set_base(self.button.base)
        self.button.over = self.button.base
        spinner = Spinner(self.button, size=18, background=mode_color(DANGER))
        spinner.place(relx=0.5, rely=0.5, x=-52, anchor="center")
        self.spinner = spinner
        run_async(self, lambda: self.app.verify_logout(name, nim, password), self.verified)

    def verified(self, status, value):
        self.busy = False
        if status != "ok":
            self.spinner.destroy()
            self.button.configure(text="Logout", state="normal")
            self.message.configure(text=value)
            for entry in (self.username, self.nim, self.password):
                entry.mark_error(True)
            shake(self.stack.panels["verify"])
            return
        self.busy = True
        self.success = SuccessCheck(self.card, "Logout berhasil!", self.app.font(15, True))
        self.success.place(x=0, y=0, relwidth=1, relheight=1)
        self.success.canvas.pack_configure(pady=(70, 8))
        session = self.app.nim

        def finish():
            if self.app.store is not None and self.app.nim == session:
                self.app.show_login()
        self.app.after(1200, finish)


class Skeleton(ctk.CTkFrame):
    """Kerangka abu-abu berdenyut yang tampil sesaat saat pindah halaman."""

    def __init__(self, master, light=False):
        self.light = light
        super().__init__(master, fg_color=WHITE_BG if light else BG, corner_radius=0)
        self.blocks = []
        layout = [(0, 0, 0.42, 38), (0.0, 56, 0.31, 90), (0.345, 56, 0.31, 90),
                  (0.69, 56, 0.31, 90), (0.0, 164, 0.38, 280), (0.40, 164, 0.60, 280)]
        for x, y, w, h in layout:
            block = ctk.CTkFrame(self, corner_radius=12, fg_color=self.shade(0), height=h)
            block.place(relx=x, x=24 if x == 0 else 12, y=y + 20, relwidth=w - 0.01)
            self.blocks.append((block, x))
        self.began = time.perf_counter()
        self.pulse()

    def shade(self, wave):
        base = WHITE_SCROLLED if self.light else mode_color(CARD)
        peak = "#FFFFFF" if self.light else mode_color(BORDER)
        return mix(base, peak, 0.2 + 0.5 * wave)

    def pulse(self):
        if not self.winfo_exists():
            return
        now = time.perf_counter() - self.began
        for block, x in self.blocks:
            block.configure(fg_color=self.shade((math.sin(now * 5 - x * 4) + 1) / 2))
        self.after(40, self.pulse)


# ============================================================
# MAIN APPLICATION
# ============================================================
class MainApplication(ctk.CTk):
    PAGES = [("Dashboard", Dashboard), ("Akun & Semester", AccountPage),
             ("Mata Kuliah", CoursesPage), ("Input Nilai", GradesPage),
             ("Grafik Nilai", ChartsPage), ("Riwayat Akademik", HistoryPage),
             ("Pengaturan", SettingsPage)]

    def __init__(self, accounts=None):
        apply_theme()
        super().__init__()
        self.accounts = accounts or AccountManager()
        self.store = None
        ctk.set_appearance_mode(DEFAULT_SETTINGS["theme"])

        installed = set(tkfont.families(self))
        self.family = next((f for f in ("Poppins", "Inter", "Segoe UI")
                            if f in installed), "Helvetica")
        self.charts = ChartManager(self.family)
        self.title(APP_NAME)
        width = min(1280, self.winfo_screenwidth() - 60)
        height = min(760, self.winfo_screenheight() - 100)
        self.geometry(f"{width}x{height}")
        self.minsize(960, 600)
        self.configure(fg_color=BG)
        self.grid_columnconfigure(1, weight=1)
        self.grid_rowconfigure(1, weight=1)
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.show_login()

    def reset_view(self):
        self.page = None
        self.current_page = "Dashboard"
        self.search_text = ""
        self.chart_kind = "Diagram Garis"
        self.combined = False  # True bila memilih Semester Gabungan
        self.chart_period = None  # pilihan periode di halaman grafik
        self.chart_excluded = set()  # semester yang tidak ikut digabung
        self.toast_widget = None
        self.nav_job = None
        self.skeleton = None
        self.reveal_next = False
        self.logout_dialog = None

    def clear_window(self):
        self.attributes("-alpha", 1.0)
        for child in self.winfo_children():
            child.destroy()
        self.reset_view()

    def show_login(self):
        self.clear_window()
        self.store = None
        LoginScreen(self).grid(row=0, column=0, rowspan=2, columnspan=2, sticky="nsew")

    def start_session(self, nim):
        opened, names = [], []
        if not self.run(lambda: (names.append(self.accounts.name_of(nim)),
                                 opened.append(self.accounts.open_store(nim)))):
            return
        self.clear_window()
        self.store = opened[0]
        self.students = StudentManager(self.store, names[0])
        self.nim = nim
        self.grades = GradeManager(self.store)
        self.courses = CourseManager(self.store, self.students)
        ctk.set_appearance_mode(self.store.settings["theme"])
        self.build_sidebar()
        self.build_header()
        self.show("Dashboard" if self.students.active_period() else "Akun & Semester")
        if self.store.load_warning:
            self.after(300, lambda: messagebox.showwarning(
                "Data", self.store.load_warning, parent=self))

    def verify_logout(self, name, nim, password):
        """Logout hanya bila data cocok dengan akun yang sedang masuk."""
        if nim.strip().lower() != self.nim.lower():
            raise ValueError("NIM bukan akun yang sedang masuk.")
        self.accounts.login(name, nim, password)

    def logout(self):
        if self.logout_dialog is not None and self.logout_dialog.winfo_exists():
            self.logout_dialog.lift()
            return
        self.logout_dialog = LogoutDialog(self)

    def font(self, size=13, bold=False):
        return ctk.CTkFont(family=self.family, size=size,
                           weight="bold" if bold else "normal")

    @staticmethod
    def make_icon(name):
        """Ikon navigasi digambar dengan Pillow (tanpa file aset)."""
        def draw(color):
            image = Image.new("RGBA", (80, 80), (0, 0, 0, 0))
            d = ImageDraw.Draw(image)
            line = {"outline": color, "width": 7}
            if name == "Dashboard":
                for x, y in ((8, 8), (44, 8), (8, 44), (44, 44)):
                    d.rounded_rectangle((x, y, x + 28, y + 28), 7, **line)
            elif name == "Akun & Semester":
                d.ellipse((24, 6, 56, 38), **line)
                d.arc((10, 44, 70, 104), 180, 360, fill=color, width=7)
            elif name == "Mata Kuliah":
                d.rounded_rectangle((14, 8, 66, 72), 6, **line)
                d.line((28, 8, 28, 72), fill=color, width=7)
            elif name == "Input Nilai":
                d.line((18, 62, 58, 22), fill=color, width=14)
                d.polygon([(8, 74), (14, 56), (26, 68)], fill=color)
                d.line((60, 12, 70, 22), fill=color, width=14)
            elif name == "Grafik Nilai":
                for x, y in ((12, 44), (34, 14), (56, 30)):
                    d.rounded_rectangle((x, y, x + 13, 72), 4, fill=color)
            elif name == "Riwayat Akademik":
                d.ellipse((8, 8, 72, 72), **line)
                d.line((40, 22, 40, 42, 56, 50), fill=color, width=7)
            else:
                for y, x in ((18, 52), (40, 24), (62, 46)):
                    d.line((8, y, 72, y), fill=color, width=6)
                    d.ellipse((x - 9, y - 9, x + 9, y + 9), fill=color)
            return image
        return ctk.CTkImage(draw("#4B5260"), draw("#B8BECA"), size=(18, 18))

    def build_sidebar(self):
        bar = ctk.CTkFrame(self, width=232, fg_color=SIDEBAR, corner_radius=0)
        bar.grid(row=0, column=0, rowspan=2, sticky="nsew")
        bar.grid_propagate(False)
        bar.pack_propagate(False)
        ctk.CTkFrame(bar, width=1, fg_color=BORDER).place(relx=1, x=-1, relheight=1)
        ctk.CTkLabel(bar, text="STUDENT GRADE\nMANAGEMENT SYSTEM", justify="left",
                     text_color=TEXT, font=self.font(15, True)).pack(
            anchor="w", padx=18, pady=(22, 20))
        ctk.CTkLabel(bar, text="MENU", text_color=MUTED, font=self.font(10, True)).pack(
            anchor="w", padx=20, pady=(0, 4))
        self.nav = {}
        for name, _ in self.PAGES:
            button = AnimatedButton(bar, text="  " + name, image=self.make_icon(name),
                                    anchor="w", height=40, corner_radius=8,
                                    fg_color=SIDEBAR, text_color=MUTED,
                                    hover_color=NEUTRAL_HOVER, font=self.font(13),
                                    command=lambda n=name: self.navigate(n))
            button.pack(fill="x", padx=12, pady=2)
            self.nav[name] = button
        # garis penanda menu aktif
        self.indicator = ctk.CTkFrame(bar, width=3, height=24, corner_radius=2,
                                      fg_color=PRIMARY)
        self.logout_button = AnimatedButton(
            bar, text="Logout", height=36, corner_radius=8, fg_color=SIDEBAR,
            border_width=1, border_color=BORDER, hover_color=NEUTRAL_HOVER,
            text_color=DANGER, font=self.font(13, True), command=self.logout)
        self.logout_button.pack(side="bottom", fill="x", padx=12, pady=(4, 16))
        ctk.CTkLabel(bar, text=f"{self.students.username}\nNIM {self.nim}", text_color=MUTED,
                     font=self.font(11), wraplength=200).pack(side="bottom", padx=12)

    def build_header(self):
        header = ctk.CTkFrame(self, fg_color="transparent")
        header.grid(row=0, column=1, sticky="ew", padx=20, pady=(14, 4))
        ctk.CTkFrame(self, height=1, fg_color=BORDER).grid(row=0, column=1, sticky="sew")
        self.heading = ctk.CTkLabel(header, text="", text_color=TEXT,
                                    font=self.font(22, True))
        self.heading.pack(side="left")
        self.quick = ctk.CTkEntry(header, width=210, height=34, fg_color=CARD,
                                  border_color=BORDER, text_color=TEXT,
                                  placeholder_text="Pencarian cepat + Enter",
                                  font=self.font(12))
        self.quick.pack(side="right")
        self.quick.bind("<Return>", self.quick_search)
        self.period_menu = ctk.CTkOptionMenu(header, width=250, height=34,
                                             fg_color=NEUTRAL, button_color=NEUTRAL,
                                             button_hover_color=NEUTRAL_HOVER,
                                             text_color=TEXT, command=self.change_period,
                                             dynamic_resizing=False, font=self.font(12))
        self.period_menu.pack(side="right", padx=10)

    def update_header(self):
        periods = self.students.periods()
        self.period_map = {period_label(p): p for p in periods}
        active = self.students.active_period()
        values = list(self.period_map)
        self.period_menu.configure(values=values + [COMBINED] if values
                                   else ["Belum ada periode"])
        if self.combined and values:
            self.period_menu.set(COMBINED)
        else:
            self.period_menu.set(period_label(active) if active else "Belum ada periode")

    def selected_periods(self):
        """Semester yang sedang ditampilkan: semua yang dicentang atau hanya yang aktif."""
        if self.combined:
            return [p for p in self.students.periods()
                    if period_label(p) not in self.chart_excluded]
        active = self.students.active_period()
        return [active] if active else []

    def selected_courses(self, query=""):
        return [c for p in self.selected_periods() for c in self.courses.all(*p, query=query)]

    def change_period(self, label):
        self.chart_period = None
        if label == COMBINED:
            self.combined = True
            self.refresh("Menampilkan semester gabungan.")
            return
        self.combined = False
        period = self.period_map.get(label)
        if period and self.run(lambda: self.students.set_active_period(period)):
            self.refresh("Periode aktif diganti.")

    def quick_search(self, _event=None):
        self.search_text = self.quick.get()
        self.show("Mata Kuliah")

    def style_tables(self):
        pick = ChartManager.pick
        scale = self._get_window_scaling()
        style = ttk.Style(self)
        style.theme_use("clam")
        style.configure("App.Treeview", background=pick(CARD), fieldbackground=pick(CARD),
                        foreground=pick(TEXT), rowheight=int(30 * scale), borderwidth=0,
                        font=(self.family, 10))
        style.configure("App.Treeview.Heading", background=pick(INPUT),
                        foreground=pick(MUTED), relief="flat", font=(self.family, 10, "bold"),
                        padding=6)
        # hilangkan bingkai putih bawaan tema "clam"
        style.layout("App.Treeview", [("Treeview.treearea", {"sticky": "nswe"})])
        style.configure("App.Treeview.Heading", bordercolor=pick(BORDER),
                        lightcolor=pick(INPUT), darkcolor=pick(INPUT))
        style.map("App.Treeview", background=[("selected", PRIMARY)],
                  foreground=[("selected", "#FFFFFF")])
        style.map("App.Treeview.Heading", background=[("active", pick(BORDER))])
        # varian terang untuk halaman putih
        style.configure("Light.Treeview", background=CARD[0], fieldbackground=CARD[0],
                        foreground=TEXT[0], rowheight=int(32 * scale), borderwidth=0,
                        font=(self.family, 10))
        style.configure("Light.Treeview.Heading", background=INPUT[0], foreground=MUTED[0],
                        relief="flat", font=(self.family, 10, "bold"), padding=6,
                        bordercolor=BORDER[0], lightcolor=INPUT[0], darkcolor=INPUT[0])
        style.layout("Light.Treeview", [("Treeview.treearea", {"sticky": "nswe"})])
        style.map("Light.Treeview", background=[("selected", PRIMARY)],
                  foreground=[("selected", "#FFFFFF")])
        style.map("Light.Treeview.Heading", background=[("active", BORDER[0])])

    def navigate(self, name):
        """Klik menu: kerangka pemuat tampil sesaat, lalu halaman dibangun."""
        if self.store is None or (name == self.current_page and self.page is not None):
            return
        if self.nav_job is not None:
            self.after_cancel(self.nav_job)
        if self.skeleton is not None and self.skeleton.winfo_exists():
            self.skeleton.destroy()
        for key, button in self.nav.items():  # menu aktif berpindah seketika
            active = key == name
            button.set_base(NEUTRAL if active else SIDEBAR)
            button.configure(text_color=TEXT if active else MUTED)
            if active:
                self.indicator.place(in_=button, x=0, rely=0.5, anchor="w")
                self.indicator.lift()
        self.skeleton = Skeleton(self, dict(self.PAGES)[name].white)
        self.skeleton.grid(row=1, column=1, sticky="nsew")

        def open_page():
            self.nav_job = None
            if self.store is None:
                return
            self.show(name)
            if self.skeleton is not None and self.skeleton.winfo_exists():
                self.skeleton.destroy()
        self.nav_job = self.after(320, open_page)

    def show(self, name):
        changed = self.page is None or name != self.current_page
        self.reveal_next = changed
        self.current_page = name
        if name != "Mata Kuliah":
            self.search_text = ""
        self.style_tables()
        self.update_header()
        for key, button in self.nav.items():
            active = key == name
            button.set_base(NEUTRAL if active else SIDEBAR)
            button.configure(text_color=TEXT if active else MUTED)
            if active:
                self.indicator.place(in_=button, x=0, rely=0.5, anchor="w")
                self.indicator.lift()
        if self.page is not None:
            self.page.destroy()
        self.heading.configure(text=name)
        self.page = dict(self.PAGES)[name](self, self)
        self.logout_button.paint()
        self.page.grid(row=1, column=1, sticky="nsew")
        if changed:
            self.slide_in(self.page)
        if self.toast_widget is not None and self.toast_widget.winfo_exists():
            self.toast_widget.lift()

    def slide_in(self, page):
        """Halaman meluncur naik dan judulnya memudar masuk."""
        def update(t):
            page.grid(row=1, column=1, sticky="nsew", pady=(round(36 * (1 - t)), 0))
            self.heading.configure(text_color=mix(mode_color(BG), mode_color(TEXT), t))

        update(0)
        tween(page, 0.3, update, done=lambda: self.heading.configure(text_color=TEXT))

    def refresh(self, message=None):
        search = self.search_text
        name = self.current_page

        def rebuild():
            if self.store is None:  # sudah logout
                return
            self.search_text = search
            self.show(name)
            if message:
                self.toast(message)

        # ditunda agar widget pemanggil selesai diproses sebelum dihancurkan
        self.after(10, rebuild)

    def run(self, action):
        """Jalankan aksi dan tampilkan pesan kesalahan yang jelas."""
        try:
            action()
            return True
        except ValueError as error:
            messagebox.showerror("Data tidak valid", str(error), parent=self)
        except PermissionError:
            messagebox.showerror("Akses ditolak", "File sedang dibuka aplikasi lain atau "
                                 "folder tidak dapat ditulis.", parent=self)
        except Exception as error:  # kesalahan tak terduga tidak menutup aplikasi
            messagebox.showerror("Terjadi kesalahan", f"{type(error).__name__}: {error}",
                                 parent=self)
        return False

    def confirm_delete(self, course_id):
        course = self.courses.get(course_id)
        if not messagebox.askyesno(
                "Konfirmasi Hapus", f"Hapus mata kuliah {course['name']} beserta nilainya?",
                parent=self):
            return False
        if self.run(lambda: self.courses.delete(course_id)):
            self.toast("Mata kuliah dihapus.")
            return True
        return False

    def toast(self, message, color=SUCCESS):
        """Notifikasi meluncur dari kanan, memantul kecil, lalu hilang sendiri."""
        if self.toast_widget is not None and self.toast_widget.winfo_exists():
            self.toast_widget.destroy()
        card = ctk.CTkFrame(self, fg_color=CARD, corner_radius=12, border_width=1,
                            border_color=color)
        self.toast_widget = card
        icon = "!" if color in (WARNING, DANGER) else "✓"
        ctk.CTkLabel(card, text=icon, width=26, height=26, corner_radius=13, fg_color=color,
                     text_color="#0A0B0E", font=self.font(13, True)).pack(
            side="left", padx=(12, 8), pady=12)
        ctk.CTkLabel(card, text=message, text_color=TEXT, font=self.font(13, True)).pack(
            side="left", padx=(0, 16))
        bar = ctk.CTkFrame(card, height=3, corner_radius=2, fg_color=color)
        bar.place(x=10, rely=1.0, y=-5, relwidth=0.92)
        card.place(relx=1.0, rely=1.0, x=-20 + 460, y=-22, anchor="se")
        card.lift()

        def slide(t):
            if card.winfo_exists():
                card.place_configure(x=-20 + round(460 * (1 - t)) - round(10 * math.sin(t * math.pi)))

        def countdown(t):
            if card.winfo_exists():
                bar.place_configure(relwidth=max(0.001, 0.92 * (1 - t)))

        def leave(t):
            if card.winfo_exists():
                card.place_configure(x=-20 + round(460 * t))

        def finish():
            if card.winfo_exists():
                card.destroy()
        tween(card, 0.45, slide)
        tween(card, 2.6, lambda t: countdown(t), delay=100)
        tween(card, 0.35, leave, delay=2700, done=finish)

    def set_theme(self, theme):
        if self.run(lambda: self.store.commit(
                lambda: self.store.settings.update(theme=theme))):
            ctk.set_appearance_mode(theme)
            self.refresh()

    def on_close(self):
        note = "" if self.accounts.persist else "\nSeluruh data akan hilang."
        if messagebox.askyesno("Keluar", "Yakin ingin keluar dari aplikasi?" + note,
                               parent=self):
            try:
                self.quit()
                self.destroy()
            except TclError:
                sys.exit(0)


if __name__ == "__main__":
    MainApplication().mainloop()
