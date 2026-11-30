"""UP Skill - single-file app (database + Tools page + main app).
Run with:  flet run main.py
"""
import asyncio
import base64
import io
import json
import os
import random
import re
import secrets
import shutil
import sqlite3
import hashlib
import time
import threading
import mimetypes
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from datetime import date, datetime, timedelta

import flet as ft

PURPLE = "#534AB7"
GREEN = "#00B894"
MINT = "#9FE1CB"
FIELD = "#F1EFFB"
INK = "#04342C"
WHITE = ft.Colors.WHITE

ADMIN_CODE = "neu-26"   # access code needed to register as an admin

# Online server (Supabase). Paste the Project URL and the "anon public" key from
# Supabase > Project Settings > API. Leave them empty to keep everything on the phone.
# Never paste the "service_role" key here.
SUPABASE_URL = os.environ.get("SUPABASE_URL", "https://tayjivaoxysbemtcztrp.supabase.co")
SUPABASE_KEY = os.environ.get("SUPABASE_KEY", "sb_publishable_eamunckaRK7CUj6P9htQ8Q_8LhuXYfo")
STORAGE_BUCKET = "files"

# Colors that change with the dark / light theme (set by apply_palette)
ACCENT = PURPLE                 # purple used for text
MUTED = ft.Colors.GREY_700      # small grey text
OVERDUE_BG = "#FDECEC"          # background of overdue task cards


def apply_palette(dark):
    global FIELD, ACCENT, MUTED, OVERDUE_BG
    if dark:
        FIELD, ACCENT, MUTED, OVERDUE_BG = "#2B2840", "#A9A2F5", ft.Colors.GREY_400, "#4A2530"
    else:
        FIELD, ACCENT, MUTED, OVERDUE_BG = "#F1EFFB", PURPLE, ft.Colors.GREY_700, "#FDECEC"


IMG_FIT = getattr(ft, "BoxFit", None) or getattr(ft, "ImageFit", None)


def avatar(b64, size=40):
    """Round profile photo (or a purple circle with a person icon)."""
    if b64:
        try:
            img = ft.Image(src=(b64 if str(b64).startswith("http") else base64.b64decode(b64)), width=size, height=size, fit=IMG_FIT.COVER)
            return ft.Container(content=img, width=size, height=size, border_radius=size / 2,
                                clip_behavior=ft.ClipBehavior.ANTI_ALIAS)
        except Exception:
            pass
    return ft.Container(content=ft.Icon(ft.Icons.PERSON, size=size * 0.6, color=WHITE),
                        width=size, height=size, border_radius=size / 2, bgcolor=PURPLE,
                        alignment=ft.Alignment(0, 0))


# ======================================================================
#  DATABASE
# ======================================================================
# Writable folder: inside a built APK the app folder is read-only, Flet provides another one
DATA_DIR = os.environ.get("FLET_APP_STORAGE_DATA") or os.path.dirname(os.path.abspath(__file__))
os.makedirs(DATA_DIR, exist_ok=True)
DB_PATH = os.path.join(DATA_DIR, "upskill.db")


def _local_run(sql, params=()):
    con = sqlite3.connect(DB_PATH, timeout=30)
    try:
        cur = con.execute(sql, params)
        con.commit()
        return cur.lastrowid
    finally:
        con.close()


def _local_query(sql, params=()):
    con = sqlite3.connect(DB_PATH, timeout=30)
    try:
        con.row_factory = sqlite3.Row
        return [dict(r) for r in con.execute(sql, params).fetchall()]
    finally:
        con.close()


# ----------------------------------------------------------------------
#  SHARED TABLES (online sync)
#  The app keeps reading and writing its local database exactly as before. When the online
#  server is set up, the tables below are mirrored with Supabase:
#    - before a read, the phone's copy is refreshed from the server (at most every 1.5 s)
#    - a write is applied locally, then the difference is sent to the server
#  Tables not listed here (users, tasks, schedule, announcements, attendance) have their own
#  online functions further down.
# ----------------------------------------------------------------------
SHARED_TABLES = {
    "activities", "teams", "team_members", "messages", "courses", "slides", "lectures",
    "quizzes", "quiz_questions", "quiz_attempts", "activity_suggestions", "tournaments",
    "tournament_registrations", "projects", "project_members", "project_invites",
    "project_tasks", "project_messages",
}
_PKS = {"team_members": ("team_id", "student_id"), "project_members": ("project_id", "student_id"),
        "project_invites": ("project_id", "student_id")}      # every other shared table uses "id"
SYNC_TTL = 1.5
_LOCK = threading.RLock()
_SYNCED = {}
_NET = {"down_until": 0.0, "notified": 0.0}
ERROR_HOOK = {"fn": None}    # main() sets this to show a message bar


def _pk(table):
    return _PKS.get(table, ("id",))


def _tables_in(sql):
    return {t.lower() for t in re.findall(r"\b(?:FROM|JOIN)\s+(\w+)", sql, re.I)}


def _write_target(sql):
    m = re.match(r"\s*(?:INSERT(?:\s+OR\s+\w+)?\s+INTO|UPDATE|DELETE\s+FROM)\s+(\w+)", sql, re.I)
    return m.group(1).lower() if m else None


def _notify(text, every=15.0):
    if time.time() - _NET["notified"] < every:
        return
    _NET["notified"] = time.time()
    try:
        if ERROR_HOOK["fn"]:
            ERROR_HOOK["fn"](text)
    except Exception:
        pass


def _pull_all(table):
    key = _pk(table)[0]
    out, offset = [], 0
    while True:
        qs = urllib.parse.urlencode({"select": "*", "order": f"{key}.asc", "limit": "1000",
                                     "offset": str(offset)})
        raw = _cloud_http("GET", f"{_base()}/rest/v1/{table}?{qs}",
                          headers={"Accept": "application/json"}, timeout=12)
        batch = json.loads(raw or b"[]")
        out += batch
        if len(batch) < 1000:
            return out
        offset += 1000


def _replace_local(table, rows):
    con = sqlite3.connect(DB_PATH, timeout=30)
    try:
        cols = [r[1] for r in con.execute(f"PRAGMA table_info({table})")]
        con.execute(f"DELETE FROM {table}")
        if rows:
            use = [c for c in cols if c in rows[0]]
            con.executemany(f"INSERT INTO {table}({','.join(use)}) VALUES ({','.join('?' * len(use))})",
                            [[r.get(c) for c in use] for r in rows])
        con.commit()
    finally:
        con.close()


def _sync(table, force=False):
    """Refresh the phone's copy of one shared table. Raises CloudError when the server can't be reached."""
    with _LOCK:
        if not force and time.time() - _SYNCED.get(table, 0) < SYNC_TTL:
            return
        _replace_local(table, _pull_all(table))
        _SYNCED[table] = time.time()


def _try_sync(table):
    """Read path: if the server is unreachable, keep showing the phone's last copy."""
    if time.time() < _NET["down_until"]:
        return
    try:
        _sync(table)
    except CloudError as ex:
        _NET["down_until"] = time.time() + 10
        _notify(str(ex))


def warm_cache(tables):
    """Refresh tables off the main thread (used by the chat refresh loop)."""
    for t in tables:
        _try_sync(t)
    mirror_users()


def _snapshot(table):
    con = sqlite3.connect(DB_PATH, timeout=30)
    try:
        con.row_factory = sqlite3.Row
        key = _pk(table)
        return {tuple(r[k] for k in key): dict(r) for r in con.execute(f"SELECT * FROM {table}")}
    finally:
        con.close()


def _push_deletes(table, key, keys):
    if len(key) == 1:
        for i in range(0, len(keys), 200):
            ids = ",".join(str(k[0]) for k in keys[i:i + 200])
            cloud_delete(table, {key[0]: f"in.({ids})"})
    else:
        for k in keys:
            cloud_delete(table, {c: f"eq.{v}" for c, v in zip(key, k)})


def _remap_ids(table, mapping):
    """The server decides row numbers: rename the phone's new rows to match."""
    con = sqlite3.connect(DB_PATH, timeout=30)
    try:
        for old in mapping:
            con.execute(f"UPDATE {table} SET id=? WHERE id=?", (-abs(old) - 1_000_000_000, old))
        for old, new in mapping.items():
            con.execute(f"UPDATE {table} SET id=? WHERE id=?", (new, -abs(old) - 1_000_000_000))
        con.commit()
    finally:
        con.close()


def _drop_local(table, row_id):
    con = sqlite3.connect(DB_PATH, timeout=30)
    try:
        con.execute(f"DELETE FROM {table} WHERE id=?", (row_id,))
        con.commit()
    finally:
        con.close()


def _push_inserts(table, key, rows):
    auto = key == ("id",)
    mapping = {}
    for row in rows:
        payload = {c: v for c, v in row.items() if not (auto and c == "id")}
        try:
            created = cloud_insert(table, payload)
        except CloudError as ex:
            if ex.code == 409:          # already there (unique rule): same as INSERT OR IGNORE
                if auto:
                    _drop_local(table, row["id"])
                continue
            raise
        if auto and created.get("id") != row["id"]:
            mapping[row["id"]] = created["id"]
    if mapping:
        _remap_ids(table, mapping)
    return mapping


def _shared_write(table, sql, params):
    with _LOCK:
        for t in _tables_in(sql) | {table}:          # make the phone's copy current first
            if t in SHARED_TABLES:
                _sync(t, force=(t == table))
        before = _snapshot(table)
        last = _local_run(sql, params)
        after = _snapshot(table)
        key = _pk(table)
        gone = [k for k in before if k not in after]
        new = [k for k in after if k not in before]
        changed = [k for k in after if k in before and after[k] != before[k]]
        try:
            if gone:
                _push_deletes(table, key, gone)
            for k in changed:
                vals = {c: v for c, v in after[k].items() if before[k].get(c) != v}
                cloud_update(table, {c: f"eq.{v}" for c, v in zip(key, k)}, vals)
            mapping = _push_inserts(table, key, [after[k] for k in new])
        except CloudError:
            _SYNCED.pop(table, None)                  # next read reloads the truth from the server
            raise
        _SYNCED[table] = time.time()
        return mapping.get(last, last)


def run(sql, params=()):
    t = _write_target(sql)
    if t in SHARED_TABLES and cloud_on():
        try:
            return _shared_write(t, sql, params)
        except CloudError as ex:
            _notify(str(ex), every=0)
            raise
    return _local_run(sql, params)


def query(sql, params=()):
    if cloud_on():
        tabs = _tables_in(sql)
        for t in tabs & SHARED_TABLES:
            _try_sync(t)
        if "users" in tabs:
            mirror_users()
    return _local_query(sql, params)


def hash_pw(pw, salt=None):
    salt = salt or secrets.token_hex(8)
    h = hashlib.pbkdf2_hmac("sha256", pw.encode(), salt.encode(), 100_000).hex()
    return f"{salt}${h}"


def check_pw(pw, stored):
    salt = stored.split("$")[0]
    return secrets.compare_digest(hash_pw(pw, salt), stored)


def add_column(table, col, decl):
    """Add a column to an existing table if it is missing (keeps old data)."""
    cols = [r["name"] for r in query(f"PRAGMA table_info({table})")]
    if col not in cols:
        run(f"ALTER TABLE {table} ADD COLUMN {col} {decl}")


# Tables added later that must have exactly these columns. If a table with the same name
# already exists with a different layout (from an older version), it is renamed to
# <name>_old (kept as a backup) and a fresh one is created.
REQUIRED_COLUMNS = {
    "activity_suggestions": ["id", "student_id", "title", "description", "kind", "status", "reason", "ts"],
    "tournaments": ["id", "title", "activity_id", "start_date", "end_date", "time", "location",
                    "description", "rules", "prize", "reg_deadline", "max_participants",
                    "created_by", "ts"],
    "tournament_registrations": ["id", "tournament_id", "student_id", "team_id", "ts"],
}


def fix_old_tables():
    for table, needed in REQUIRED_COLUMNS.items():
        cols = [r["name"] for r in query(f"PRAGMA table_info({table})")]
        if cols and not set(needed) <= set(cols):
            backup, n = f"{table}_old", 1
            while query(f"PRAGMA table_info({backup})"):
                n += 1
                backup = f"{table}_old{n}"
            run(f"ALTER TABLE {table} RENAME TO {backup}")


def init_db():
    fix_old_tables()
    con = sqlite3.connect(DB_PATH)
    con.executescript("""
    CREATE TABLE IF NOT EXISTS users(student_id TEXT PRIMARY KEY, name TEXT, pw TEXT,
        interests TEXT DEFAULT '', role TEXT DEFAULT 'student');
    CREATE TABLE IF NOT EXISTS sessions(id INTEGER PRIMARY KEY AUTOINCREMENT, code TEXT,
        course TEXT, created TEXT, expires TEXT);
    CREATE TABLE IF NOT EXISTS attendance(id INTEGER PRIMARY KEY AUTOINCREMENT, student_id TEXT,
        session_id INTEGER, course TEXT, ts TEXT, UNIQUE(student_id, session_id));
    CREATE TABLE IF NOT EXISTS tasks(id INTEGER PRIMARY KEY AUTOINCREMENT, student_id TEXT,
        title TEXT, course TEXT, due TEXT, done INTEGER DEFAULT 0);
    CREATE TABLE IF NOT EXISTS schedule(id INTEGER PRIMARY KEY AUTOINCREMENT, day TEXT,
        time TEXT, course TEXT, room TEXT);
    CREATE TABLE IF NOT EXISTS announcements(id INTEGER PRIMARY KEY AUTOINCREMENT, title TEXT,
        body TEXT, ts TEXT);
    CREATE TABLE IF NOT EXISTS activities(id INTEGER PRIMARY KEY AUTOINCREMENT, title TEXT,
        description TEXT, tags TEXT, date TEXT);
    CREATE TABLE IF NOT EXISTS teams(id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT,
        activity_id INTEGER, description TEXT, owner TEXT);
    CREATE TABLE IF NOT EXISTS team_members(team_id INTEGER, student_id TEXT,
        PRIMARY KEY(team_id, student_id));
    CREATE TABLE IF NOT EXISTS messages(id INTEGER PRIMARY KEY AUTOINCREMENT, team_id INTEGER,
        student_id TEXT, text TEXT, ts TEXT);
    CREATE TABLE IF NOT EXISTS deleted_ids(student_id TEXT PRIMARY KEY, ts TEXT);
    CREATE TABLE IF NOT EXISTS courses(id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT UNIQUE,
        created_by TEXT);
    CREATE TABLE IF NOT EXISTS slides(id INTEGER PRIMARY KEY AUTOINCREMENT, course_id INTEGER,
        title TEXT, filename TEXT, size INTEGER, data TEXT, uploaded_by TEXT, ts TEXT);
    CREATE TABLE IF NOT EXISTS lectures(id INTEGER PRIMARY KEY AUTOINCREMENT, course TEXT,
        title TEXT, date TEXT, created_by TEXT, pdf_name TEXT DEFAULT '', pdf_path TEXT DEFAULT '',
        pdf_size INTEGER DEFAULT 0, video_name TEXT DEFAULT '', video_path TEXT DEFAULT '',
        video_size INTEGER DEFAULT 0);
    CREATE TABLE IF NOT EXISTS quizzes(id INTEGER PRIMARY KEY AUTOINCREMENT, lecture_id INTEGER,
        title TEXT, published INTEGER DEFAULT 0, closed INTEGER DEFAULT 0, created_by TEXT, ts TEXT);
    CREATE TABLE IF NOT EXISTS quiz_questions(id INTEGER PRIMARY KEY AUTOINCREMENT, quiz_id INTEGER,
        pos INTEGER, text TEXT, o1 TEXT, o2 TEXT, o3 TEXT, o4 TEXT, correct INTEGER);
    CREATE TABLE IF NOT EXISTS quiz_attempts(id INTEGER PRIMARY KEY AUTOINCREMENT, quiz_id INTEGER,
        student_id TEXT, answers TEXT, score INTEGER, total INTEGER, ts TEXT,
        UNIQUE(quiz_id, student_id));
    CREATE TABLE IF NOT EXISTS activity_suggestions(id INTEGER PRIMARY KEY AUTOINCREMENT,
        student_id TEXT, title TEXT, description TEXT, kind TEXT, status TEXT DEFAULT 'pending',
        reason TEXT DEFAULT '', ts TEXT);
    CREATE TABLE IF NOT EXISTS tournaments(id INTEGER PRIMARY KEY AUTOINCREMENT, title TEXT,
        activity_id INTEGER, start_date TEXT, end_date TEXT, time TEXT DEFAULT '',
        location TEXT DEFAULT '', description TEXT DEFAULT '', rules TEXT DEFAULT '',
        prize TEXT DEFAULT '', reg_deadline TEXT, max_participants INTEGER DEFAULT 0,
        created_by TEXT, ts TEXT);
    CREATE TABLE IF NOT EXISTS tournament_registrations(id INTEGER PRIMARY KEY AUTOINCREMENT,
        tournament_id INTEGER, student_id TEXT, team_id INTEGER DEFAULT 0, ts TEXT);
    CREATE TABLE IF NOT EXISTS projects(id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT,
        description TEXT DEFAULT '', owner TEXT, ts TEXT);
    CREATE TABLE IF NOT EXISTS project_members(project_id INTEGER, student_id TEXT,
        PRIMARY KEY(project_id, student_id));
    CREATE TABLE IF NOT EXISTS project_invites(project_id INTEGER, student_id TEXT,
        invited_by TEXT, ts TEXT, PRIMARY KEY(project_id, student_id));
    CREATE TABLE IF NOT EXISTS project_tasks(id INTEGER PRIMARY KEY AUTOINCREMENT, project_id INTEGER,
        title TEXT, assignee TEXT DEFAULT '', due TEXT DEFAULT '', done INTEGER DEFAULT 0,
        created_by TEXT, ts TEXT);
    CREATE TABLE IF NOT EXISTS project_messages(id INTEGER PRIMARY KEY AUTOINCREMENT, project_id INTEGER,
        task_id INTEGER DEFAULT 0, student_id TEXT, text TEXT, ts TEXT);
    """)
    con.commit()
    con.close()

    add_column("users", "grp", "TEXT DEFAULT ''")        # student's group (A or B)
    add_column("users", "photo", "TEXT DEFAULT ''")      # profile photo (base64)
    add_column("users", "theme", "TEXT DEFAULT 'light'") # 'light' or 'dark'
    add_column("tasks", "assigned_by", "TEXT DEFAULT ''")  # admin who sent the task
    add_column("schedule", "grp", "TEXT DEFAULT 'A'")    # old lectures go to group A
    had_kind = "kind" in [r["name"] for r in query("PRAGMA table_info(activities)")]
    add_column("activities", "kind", "TEXT DEFAULT 'individual'")  # 'individual' or 'team'
    if not had_kind and not cloud_on():
        run("""UPDATE activities SET kind='team' WHERE title IN
               ('AI Hackathon','Robotics Club','Data Science Study Group','Football Tournament')""")
    add_column("sessions", "lecture_id", "INTEGER DEFAULT 0")  # attendance session -> lecture
    add_column("sessions", "active", "INTEGER DEFAULT 0")      # 1 while the instructor keeps it open

    # No default admin account: instructors register themselves with the admin access code.
    # An old default "admin" account (still using the default password) is removed.
    old = query("SELECT pw FROM users WHERE student_id='admin' AND role='admin'")
    if old and check_pw("admin123", old[0]["pw"]):
        run("DELETE FROM users WHERE student_id='admin'")
    if not query("SELECT 1 FROM activities"):
        seed = [
            ("AI Hackathon", "24-hour hackathon to build AI projects in teams.", "2026-12-15", "team"),
            ("Robotics Club", "Build and program small robots.", "2026-12-10", "team"),
            ("Data Science Study Group", "Weekly sessions on pandas, statistics and Kaggle.", "2026-12-05", "team"),
            ("Football Tournament", "Faculty football tournament.", "2026-12-20", "team"),
            ("Public Speaking Workshop", "Improve your presentation and debate skills.", "2026-12-12", "individual"),
            ("Photography Walk", "Campus photography day.", "2026-12-18", "individual"),
            ("Chess Championship", "Individual chess championship, open to everyone.", "2026-12-22", "individual"),
        ]
        for t, d, dt, k in seed:
            try:
                run("INSERT INTO activities(title,description,tags,date,kind) VALUES (?,?,?,?,?)",
                    (t, d, "", dt, k))
            except CloudError:
                break
    if not query("SELECT 1 FROM schedule"):
        for s in [("Saturday", "09:00-11:00", "Machine Learning", "Hall A"),
                  ("Sunday", "11:00-13:00", "Data Structures", "Lab 2"),
                  ("Monday", "10:00-12:00", "Linear Algebra", "Hall B")]:
            run("INSERT INTO schedule(day,time,course,room) VALUES (?,?,?,?)", s)
    if not query("SELECT 1 FROM announcements"):
        run("INSERT INTO announcements(title,body,ts) VALUES (?,?,?)",
            ("Welcome to UP Skill", "Use Academic for attendance, quizzes and summaries.",
             datetime.now().strftime("%Y-%m-%d %H:%M")))


# ======================================================================
#  TOOLS PAGE (Tasks, Schedules, Announcements, Maps)
# ======================================================================
DAYS = ["Saturday", "Sunday", "Monday", "Tuesday", "Wednesday", "Thursday"]
GROUPS = ["A", "B"]

# TODO: replace with your university's real coordinates
# (Google Maps: right-click a place, then click the coordinates to copy them)
CAMPUS_PLACES = [
    {"name": "Faculty of Computers & AI", "lat": 30.5877, "lon": 31.5020},
    {"name": "Library", "lat": 30.5881, "lon": 31.5026},
    {"name": "Cafeteria", "lat": 30.5872, "lon": 31.5014},
    {"name": "Main Gate", "lat": 30.5868, "lon": 31.5030},
]


def card(*controls, **kw):
    return ft.Container(content=ft.Column(list(controls), spacing=4),
                        bgcolor=FIELD, border_radius=10, padding=12, **kw)


def action_button(text, on_click):
    return ft.Button(text, on_click=on_click, bgcolor=GREEN, color="#04342C", height=42)


# ---------------------------------------------------------------- Tasks
def parse_due(s):
    """Due is stored as 'YYYY-MM-DD HH:MM'. Old tasks with only a date end at 23:59."""
    s = (s or "").strip()
    for fmt in ("%Y-%m-%d %H:%M", "%Y-%m-%d"):
        try:
            d = datetime.strptime(s, fmt)
            return d if fmt != "%Y-%m-%d" else d.replace(hour=23, minute=59)
        except ValueError:
            pass
    return datetime.max


def time_left(due_dt):
    secs = int((due_dt - datetime.now()).total_seconds())
    late = secs < 0
    secs = abs(secs)
    days, rem = divmod(secs, 86400)
    hours, rem = divmod(rem, 3600)
    mins = rem // 60
    if days:
        txt = f"{days}d {hours}h"
    elif hours:
        txt = f"{hours}h {mins}m"
    else:
        txt = f"{mins}m"
    return f"Overdue by {txt}" if late else f"{txt} left"


TASK_SELECT = """SELECT t.*, (SELECT u.name FROM users u WHERE u.student_id=t.assigned_by)
                 AS admin_name FROM tasks t"""


def tasks_view(user):
    is_admin = user["role"] == "admin"
    items = ft.Column(spacing=8)

    def task_row(t, state):
        due_dt = parse_due(t["due"])
        top = f"{t['title']}  ·  {t['course']}"
        if is_admin:
            top += f"  ·  student {t['student_id']}"
        due_txt = due_dt.strftime("%Y-%m-%d %H:%M")

        if state == "done":
            lines = [ft.Text(top, color=ft.Colors.GREY,
                             style=ft.TextStyle(decoration=ft.TextDecoration.LINE_THROUGH)),
                     ft.Text(f"Due {due_txt}", size=12, color=ft.Colors.GREY)]
            right = ft.Icon(ft.Icons.CHECK_CIRCLE, color=GREEN)
        else:
            overdue = state == "overdue"
            lines = [ft.Text(top),
                     ft.Text(f"Due {due_txt}  ·  {time_left(due_dt)}", size=12,
                             color="red" if overdue else MUTED,
                             weight=ft.FontWeight.BOLD if overdue else None)]
            right = (ft.Container() if is_admin else
                     ft.TextButton("Done", on_click=lambda e, tid=t["id"]: mark_done(tid)))
        if t.get("admin_name"):
            lines.insert(1, ft.Text(f"Assigned by {t['admin_name']}", size=12, color=MUTED))
        return ft.Container(
            content=ft.Row([ft.Column(lines, spacing=2, expand=True), right]),
            bgcolor=OVERDUE_BG if state == "overdue" else FIELD,
            border_radius=10, padding=ft.Padding.symmetric(horizontal=12, vertical=6))

    def section(title, color, rows, state):
        if not rows:
            return []
        return [ft.Text(f"{title} ({len(rows)})", weight=ft.FontWeight.BOLD, color=color, size=16)] + \
               [task_row(t, state) for t in rows]

    def refresh(update=True):
        try:
            rows = tasks_fetch(user)
        except CloudError as ex:
            items.controls = [cloud_error_card(ex, refresh)]
            if update:
                items.update()
            return
        rows.sort(key=lambda t: parse_due(t["due"]))
        now = datetime.now()
        overdue = [t for t in rows if not t["done"] and parse_due(t["due"]) < now]
        upcoming = [t for t in rows if not t["done"] and parse_due(t["due"]) >= now]
        done = [t for t in rows if t["done"]]
        items.controls = (section("Overdue", "red", overdue, "overdue")
                          + section("Upcoming", ACCENT, upcoming, "upcoming")
                          + section("Completed", GREEN, done, "done")
                          ) or [ft.Text("No tasks yet")]
        if update:
            items.update()

    def mark_done(tid):
        try:
            task_set_done(tid)
        except CloudError as ex:
            items.controls = [cloud_error_card(ex, refresh)]
            items.update()
            return
        refresh()

    refresh(update=False)
    controls = []

    if is_admin:
        title = ft.TextField(label="Task")
        course = ft.TextField(label="Course")
        due_date = ft.TextField(label="Due date (YYYY-MM-DD)", value=str(date.today()))
        due_time = ft.TextField(label="Due time (HH:MM, 24-hour)", value="23:59")
        target = ft.TextField(label="Student ID (leave empty for all students)")
        msg = ft.Text("", color="red", size=13)

        def add_task(e):
            if not title.value.strip():
                msg.value = "Enter a task title"
                msg.update()
                return
            try:
                due_dt = datetime.strptime(
                    f"{due_date.value.strip()} {due_time.value.strip()}", "%Y-%m-%d %H:%M")
            except ValueError:
                msg.value = "Use date 2026-12-31 and time like 14:30"
                msg.update()
                return
            if due_dt < datetime.now():
                msg.value = "The deadline is already in the past"
                msg.update()
                return
            sid = target.value.strip()
            try:
                targets = student_ids(sid or None)
                if not targets:
                    msg.value = "No student with this ID" if sid else "No students registered yet"
                    msg.update()
                    return
                tasks_add(targets, title.value.strip(), course.value,
                          due_dt.strftime("%Y-%m-%d %H:%M"), user["student_id"])
            except CloudError as ex:
                msg.value = str(ex)
                msg.update()
                return
            title.value = ""
            course.value = ""
            target.value = ""
            title.update()
            course.update()
            target.update()
            msg.value = ""
            msg.update()
            refresh()

        controls += [ft.Text("Assign a task", weight=ft.FontWeight.BOLD),
                     title, course, due_date, due_time, target, msg,
                     action_button("Add task", add_task), ft.Divider()]
    controls.append(items)
    return ft.Column(controls, spacing=10)


# ---------------------------------------------------------------- Schedules
def schedule_view(user):
    is_admin = user["role"] == "admin"
    holder = ft.Container()

    def show_picker(update=True):
        msg = ft.Text("", color="red", size=13)
        choice = ft.Dropdown(label="Your group", options=[ft.DropdownOption(g) for g in GROUPS])

        def confirm(e):
            if not choice.value:
                msg.value = "Choose Group A or B"
                msg.update()
                return
            try:
                user_update(user, grp=choice.value)
            except CloudError as ex:
                msg.value = str(ex)
                msg.update()
                return
            show_schedule(choice.value)

        holder.content = ft.Column([
            ft.Text("Choose your group", size=18, weight=ft.FontWeight.BOLD),
            ft.Text("You can change your group later from your profile.", size=13),
            choice, msg, action_button("Confirm", confirm)], spacing=10)
        if update:
            holder.update()

    def delete_lecture(lid, group):
        try:
            schedule_delete(lid)
        except CloudError as ex:
            holder.content = cloud_error_card(ex, lambda: show_schedule(group))
            holder.update()
            return
        show_schedule(group)

    def build_table(rows, group):
        head = lambda t: ft.DataColumn(ft.Text(t, weight=ft.FontWeight.BOLD, color=WHITE))
        columns = [head("Day"), head("Time"), head("Course"), head("Room")]
        if is_admin:
            columns.append(head(""))
        data_rows = []
        for r in rows:
            cells = [ft.DataCell(ft.Text(r["day"], weight=ft.FontWeight.BOLD, color=ACCENT)),
                     ft.DataCell(ft.Text(r["time"])),
                     ft.DataCell(ft.Text(r["course"])),
                     ft.DataCell(ft.Text(r["room"]))]
            if is_admin:
                cells.append(ft.DataCell(ft.IconButton(
                    icon=ft.Icons.DELETE, icon_color="red", tooltip="Remove lecture",
                    on_click=lambda e, lid=r["id"]: delete_lecture(lid, group))))
            data_rows.append(ft.DataRow(cells=cells))
        table = ft.DataTable(columns=columns, rows=data_rows, heading_row_color=PURPLE,
                             bgcolor=FIELD, border_radius=10, column_spacing=22)
        return ft.Row([table], scroll=ft.ScrollMode.AUTO)

    def show_schedule(group, update=True):
        try:
            rows = schedule_fetch(group)
        except CloudError as ex:
            holder.content = cloud_error_card(ex, lambda: show_schedule(group))
            if update:
                holder.update()
            return
        rows.sort(key=lambda r: (DAYS.index(r["day"]) if r["day"] in DAYS else 99, r["time"]))

        own = user.get("grp") if not is_admin else None
        switch = ft.Row([
            ft.Button(f"Group {g}" + (" (yours)" if g == own else ""),
                      on_click=lambda e, g=g: show_schedule(g),
                      bgcolor=PURPLE if g == group else FIELD,
                      color=WHITE if g == group else ACCENT)
            for g in GROUPS], spacing=8)

        controls = [switch,
                    ft.Text(f"Group {group} schedule", size=18, weight=ft.FontWeight.BOLD),
                    build_table(rows, group) if rows else ft.Text("No lectures yet")]

        if is_admin:
            grp_pick = ft.Dropdown(label="Group", value=group,
                                   options=[ft.DropdownOption(g) for g in GROUPS])
            day = ft.Dropdown(label="Day", value=DAYS[0],
                              options=[ft.DropdownOption(d) for d in DAYS])
            tm = ft.TextField(label="Time", value="10:00-12:00")
            course = ft.TextField(label="Course")
            room = ft.TextField(label="Room")
            msg = ft.Text("", color="red", size=13)

            def add_lecture(e):
                if not course.value.strip():
                    msg.value = "Enter the course name"
                    msg.update()
                    return
                try:
                    schedule_add(day.value, tm.value, course.value.strip(), room.value, grp_pick.value)
                except CloudError as ex:
                    msg.value = str(ex)
                    msg.update()
                    return
                show_schedule(grp_pick.value)

            controls += [ft.Divider(), ft.Text("Add a lecture", weight=ft.FontWeight.BOLD),
                         grp_pick, day, tm, course, room, msg,
                         action_button("Add lecture", add_lecture)]

        holder.content = ft.Column(controls, spacing=10)
        if update:
            holder.update()

    if is_admin:
        show_schedule("A", update=False)
    elif user.get("grp"):
        show_schedule(user["grp"], update=False)
    else:
        show_picker(update=False)
    return holder


# ---------------------------------------------------------------- Announcements
def announcements_view(user):
    items = ft.Column(spacing=8)

    def refresh(update=True):
        try:
            rows = announce_fetch()
        except CloudError as ex:
            items.controls = [cloud_error_card(ex, refresh)]
            if update:
                items.update()
            return
        items.controls = [
            card(ft.Text(a["title"], weight=ft.FontWeight.BOLD),
                 ft.Text(a["ts"], size=12, color=MUTED),
                 ft.Text(a["body"]))
            for a in rows] or [ft.Text("No announcements yet")]
        if update:
            items.update()

    refresh(update=False)
    controls = []

    if user["role"] == "admin":
        title = ft.TextField(label="Title")
        body = ft.TextField(label="Announcement", multiline=True, min_lines=2)

        def post(e):
            if title.value.strip():
                try:
                    announce_add(title.value.strip(), body.value,
                                 datetime.now().strftime("%Y-%m-%d %H:%M"))
                except CloudError as ex:
                    items.controls = [cloud_error_card(ex, refresh)]
                    items.update()
                    return
                title.value = ""
                body.value = ""
                title.update()
                body.update()
                refresh()

        controls += [title, body, action_button("Post", post), ft.Divider()]
    controls.append(items)
    return ft.Column(controls, spacing=10)


# ---------------------------------------------------------------- Maps
def maps_view(user):
    cards = []
    for p in CAMPUS_PLACES:
        url = f"https://www.google.com/maps?q={p['lat']},{p['lon']}"
        cards.append(card(
            ft.Text(p["name"], weight=ft.FontWeight.BOLD),
            ft.Button("Open in Google Maps", url=url, bgcolor=PURPLE, color=WHITE)))
    return ft.Column(cards, spacing=8)


# ---------------------------------------------------------------- Tools page
def tools_view(user):
    names = ["Tasks", "Schedules", "Announcements", "Maps"]
    builders = {"Tasks": tasks_view, "Schedules": schedule_view,
                "Announcements": announcements_view, "Maps": maps_view}
    content = ft.Container()
    tab_row = ft.Row(scroll=ft.ScrollMode.AUTO, spacing=8)

    def select(name, update=True):
        content.content = builders[name](user)
        tab_row.controls = [
            ft.Button(n, on_click=lambda e, n=n: select(n),
                      bgcolor=PURPLE if n == name else FIELD,
                      color=WHITE if n == name else ACCENT)
            for n in names]
        if update:
            tab_row.update()
            content.update()

    select("Tasks", update=False)
    return ft.Column([ft.Text("Tools", size=26, weight=ft.FontWeight.BOLD), tab_row, content],
                     spacing=12)


# ======================================================================
#  ACADEMIC PAGE (QR Attendance, Lecture PDF/Video, Instructor Quiz, Lecture Slides)
# ======================================================================
_PICKER = {}


def get_picker(page):
    """One shared file chooser for the whole app."""
    if "p" not in _PICKER:
        p = ft.FilePicker()
        try:
            page.services.append(p)
        except Exception:
            page.overlay.append(p)
        _PICKER["p"] = p
    return _PICKER["p"]


async def pick_file(page, extensions=None):
    """Open the file chooser. Returns (file name, bytes or None), or None if cancelled."""
    picker = get_picker(page)
    if extensions:
        files = await picker.pick_files(allow_multiple=False,
                                        file_type=ft.FilePickerFileType.CUSTOM,
                                        allowed_extensions=extensions)
    else:
        files = await picker.pick_files(allow_multiple=False,
                                        file_type=ft.FilePickerFileType.IMAGE)
    if not files:
        return None
    f = files[0]
    data = None
    if getattr(f, "path", None):
        with open(f.path, "rb") as fh:
            data = fh.read()
    elif getattr(f, "bytes", None):
        data = f.bytes
    return f.name, data


# ---- simple "AI": no extra libraries, just word frequencies
STOP = set("""the a an and or of to in on for with is are was were be been being it its this that these
those as at by from but not no can will would should could has have had do does did into than then so
such also their there which who whom what when where how about over under between each other more most
some any all one two use used using في من على إلى عن هذا هذه ذلك التي الذي أن إن كان كانت مع هو هي ما
لا أو ثم كل قد بين""".split())


def _words(s):
    return [w for w in re.findall(r"[^\W\d_]+", s.lower()) if len(w) >= 3 and w not in STOP]


def fmt_size(n):
    n = n or 0
    return f"{n / 1_000_000:.1f} MB" if n >= 1_000_000 else f"{max(1, n // 1000)} KB"


# ---------------------------------------------------------------- Lecture files and helpers
LECT_DIR = os.path.join(DATA_DIR, "lectures")
os.makedirs(LECT_DIR, exist_ok=True)
MAX_VIDEO = 250_000_000   # about 20 minutes of normal-quality video
MAX_PDF = 30_000_000
VIDEO_EXT = ["mp4", "mov", "mkv", "webm", "avi"]
MIN_Q, MAX_Q = 5, 10      # questions allowed in one quiz


async def pick_to_disk(page, extensions, dest_base, max_bytes):
    """Choose a file and copy it into the app folder.
    Returns (original name, size, saved path), or None if cancelled.
    Raises ValueError with a readable message when the file can't be used."""
    files = await get_picker(page).pick_files(
        allow_multiple=False, file_type=ft.FilePickerFileType.CUSTOM,
        allowed_extensions=extensions)
    if not files:
        return None
    f = files[0]
    dest = dest_base + os.path.splitext(f.name)[1].lower()
    if getattr(f, "path", None):
        size = os.path.getsize(f.path)
        if size > max_bytes:
            raise ValueError(f"File is too large (max {fmt_size(max_bytes)})")
        shutil.copyfile(f.path, dest)
    elif getattr(f, "bytes", None):
        size = len(f.bytes)
        if size > max_bytes:
            raise ValueError(f"File is too large (max {fmt_size(max_bytes)})")
        with open(dest, "wb") as fh:
            fh.write(f.bytes)
    else:
        raise ValueError("Could not read this file")
    return f.name, size, dest


def is_url(path):
    return str(path or "").startswith("http")


def file_ok(path):
    return bool(path) and (is_url(path) or os.path.exists(path))


def remove_file(path):
    """Delete a stored file: a local file, or an uploaded one (a link into the online storage)."""
    try:
        if is_url(path):
            inner = _own_photo_path(path)
            if inner:
                storage_delete(inner)
        elif path and os.path.exists(path):
            os.remove(path)
    except (OSError, CloudError):
        pass


def local_copy(path):
    """Return a file on the phone for this path. Online files are downloaded once and kept."""
    if not is_url(path):
        return path
    folder = os.path.join(DATA_DIR, "cache")
    os.makedirs(folder, exist_ok=True)
    ext = os.path.splitext(urllib.parse.urlparse(path).path)[1]
    dest = os.path.join(folder, hashlib.sha1(path.encode()).hexdigest() + ext)
    if not os.path.exists(dest):
        try:
            with urllib.request.urlopen(path, timeout=120) as r, open(dest + ".part", "wb") as fh:
                shutil.copyfileobj(r, fh)
            os.replace(dest + ".part", dest)
        except (urllib.error.URLError, OSError, TimeoutError):
            raise CloudError("Could not download the file. Check your internet and try again.")
    return dest


def publish_file(local_path, key):
    """Online mode: upload a file from the phone to the online storage and return its link.
    Offline mode: keep it on the phone and return its path."""
    if not cloud_on():
        return local_path
    ext = os.path.splitext(local_path)[1].lower()
    ctype = mimetypes.guess_type("x" + ext)[0] or "application/octet-stream"
    url = storage_upload(key + ext, local_path, ctype)
    remove_file(local_path)
    return url


def slide_store(data, fname, cid):
    """What to keep in slides.data: the online link, or (offline) the file itself as text."""
    if not cloud_on():
        return base64.b64encode(data).decode()
    safe = re.sub(r"[^A-Za-z0-9._-]", "_", fname)
    ctype = mimetypes.guess_type(fname)[0] or "application/octet-stream"
    return storage_upload(f"slides/{cid}_{secrets.token_hex(3)}_{safe}", data, ctype)


def slide_bytes(stored):
    if not is_url(stored):
        return base64.b64decode(stored)
    try:
        with urllib.request.urlopen(stored, timeout=120) as r:
            return r.read()
    except (urllib.error.URLError, OSError, TimeoutError):
        raise CloudError("Could not download the file. Check your internet and try again.")


async def save_copy(page, path, name):
    """Let the user save a copy of a stored file. Returns a status message."""
    try:
        path = await asyncio.to_thread(local_copy, path)
    except CloudError as ex:
        return str(ex)
    with open(path, "rb") as fh:
        raw = fh.read()
    try:
        dest = await get_picker(page).save_file(file_name=name, src_bytes=raw)
        if dest and not os.path.exists(dest):
            with open(dest, "wb") as fh:
                fh.write(raw)
        return f"Saved: {dest}" if dest else ""
    except Exception:
        folder = os.path.join(DATA_DIR, "downloads")
        os.makedirs(folder, exist_ok=True)
        p = os.path.join(folder, name)
        with open(p, "wb") as fh:
            fh.write(raw)
        return f"Saved in the app folder: {p}"


def lecture_label(l):
    return f"{l['course']} · {l['title']}"


def lecture_options():
    rows = query("SELECT * FROM lectures ORDER BY id DESC")
    return rows, [ft.DropdownOption(key=str(l["id"]), text=lecture_label(l)) for l in rows]


def delete_quiz(qid):
    run("DELETE FROM quiz_attempts WHERE quiz_id=?", (qid,))
    run("DELETE FROM quiz_questions WHERE quiz_id=?", (qid,))
    run("DELETE FROM quizzes WHERE id=?", (qid,))


def delete_lecture(lid):
    rows = query("SELECT pdf_path, video_path FROM lectures WHERE id=?", (lid,))
    if rows:
        remove_file(rows[0]["pdf_path"])
        remove_file(rows[0]["video_path"])
    for q in query("SELECT id FROM quizzes WHERE lecture_id=?", (lid,)):
        delete_quiz(q["id"])
    run("DELETE FROM lectures WHERE id=?", (lid,))


def qr_image(text, size=220):
    """QR code image made with the small pure-Python 'segno' library."""
    try:
        import segno
        buf = io.BytesIO()
        segno.make(text, error="m").save(buf, kind="png", scale=8, border=2)
        return ft.Image(src=buf.getvalue(), width=size, height=size)
    except Exception:
        return ft.Text("QR library missing. Run: pip install segno", color="red", size=13)


def video_player(path):
    try:
        import flet_video as ftv
        return ftv.Video(playlist=[ftv.VideoMedia(path)], autoplay=False,
                         aspect_ratio=16 / 9, height=240)
    except Exception as ex:
        return ft.Text(f"Video player is not available ({ex}). Run: pip install flet-video",
                       color="red", size=13)


def pdf_viewer(page, path, name):
    """Show the PDF page by page inside the app (needs PyMuPDF)."""
    try:
        path = local_copy(path)
    except CloudError as ex:
        return ft.Text(str(ex), color="red", size=13)
    try:
        try:
            import pymupdf as fitz
        except ImportError:
            import fitz
        doc = fitz.open(path)
    except Exception:
        note = ft.Text("", size=13)

        async def save(e):
            note.value = await save_copy(page, path, name or "lecture.pdf")
            note.update()

        return ft.Column([
            ft.Text("The in-app PDF viewer is not available. Run: pip install pymupdf",
                    color="red", size=13),
            ft.Button("Save a copy", on_click=save, bgcolor=PURPLE, color=WHITE), note])

    n = len(doc)
    pos = {"i": 0}
    shown = ft.Container()
    label = ft.Text("", size=13)

    def render(update=True):
        pix = doc[pos["i"]].get_pixmap(matrix=fitz.Matrix(2, 2))
        shown.content = ft.Image(src=pix.tobytes("png"), width=320, fit=IMG_FIT.CONTAIN)
        label.value = f"Page {pos['i'] + 1} of {n}"
        if update:
            shown.update()
            label.update()

    def go(step):
        pos["i"] = max(0, min(n - 1, pos["i"] + step))
        render()

    render(update=False)
    return ft.Column([
        shown,
        ft.Row([ft.IconButton(icon=ft.Icons.CHEVRON_LEFT, on_click=lambda e: go(-1)),
                label,
                ft.IconButton(icon=ft.Icons.CHEVRON_RIGHT, on_click=lambda e: go(1))],
               alignment=ft.MainAxisAlignment.CENTER)], spacing=6)


# ======================================================================
#  ONLINE SERVER (Supabase): shared database + file storage
#  Works with plain HTTPS calls, so no extra library is needed.
#  When SUPABASE_URL / SUPABASE_KEY are empty the app keeps working on this phone only.
# ======================================================================
class CloudError(Exception):
    def __init__(self, message, code=0):
        super().__init__(message)
        self.code = code


def cloud_on():
    return bool(SUPABASE_URL.strip() and SUPABASE_KEY.strip())


def _base():
    return SUPABASE_URL.strip().rstrip("/")


def _cloud_http(method, url, body=None, headers=None, length=None, timeout=20):
    req = urllib.request.Request(url, data=body, method=method)
    key = SUPABASE_KEY.strip()
    hdr = {"apikey": key}
    if not key.startswith("sb_"):       # new "publishable" keys go in apikey only; old anon keys are JWTs
        hdr["Authorization"] = "Bearer " + key
    hdr.update(headers or {})
    if length is not None:
        hdr["Content-Length"] = str(length)
    for k, v in hdr.items():
        req.add_header(k, v)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.read()
    except urllib.error.HTTPError as ex:
        detail = ex.read().decode("utf-8", "ignore")[:300]
        hint = ""
        if ex.code in (401, 403):
            hint = " (check the key and that supabase_setup.sql was run)"
        elif ex.code == 404:
            hint = " (did you run supabase_setup.sql?)"
        raise CloudError(f"Server error {ex.code}{hint}: {detail}", ex.code)
    except (urllib.error.URLError, TimeoutError, OSError):
        raise CloudError("No connection to the server. Check your internet and try again.")


def cloud_rows(table, params=None, order=None, limit=None):
    """SELECT rows. params are PostgREST filters, e.g. {"code": "eq.AB12CD", "id": "in.(1,2)"}."""
    qs = {"select": "*"}
    qs.update(params or {})
    if order:
        qs["order"] = order
    if limit:
        qs["limit"] = str(limit)
    url = f"{_base()}/rest/v1/{table}?{urllib.parse.urlencode(qs)}"
    return json.loads(_cloud_http("GET", url, headers={"Accept": "application/json"}) or b"[]")


def cloud_insert(table, row):
    """INSERT one row and return it (with its new id)."""
    raw = _cloud_http("POST", f"{_base()}/rest/v1/{table}", body=json.dumps(row).encode("utf-8"),
                      headers={"Content-Type": "application/json", "Prefer": "return=representation"})
    return json.loads(raw)[0]


def cloud_update(table, params, values):
    url = f"{_base()}/rest/v1/{table}?{urllib.parse.urlencode(params)}"
    _cloud_http("PATCH", url, body=json.dumps(values).encode("utf-8"),
                headers={"Content-Type": "application/json", "Prefer": "return=minimal"})


def cloud_delete(table, params):
    url = f"{_base()}/rest/v1/{table}?{urllib.parse.urlencode(params)}"
    _cloud_http("DELETE", url)


def storage_url(path):
    return f"{_base()}/storage/v1/object/public/{STORAGE_BUCKET}/{urllib.parse.quote(path)}"


def storage_upload(path, source, content_type="application/octet-stream"):
    """Upload to the file storage. source = bytes, or the path of a file on the phone
    (streamed from disk, so big videos do not fill the memory). Returns the public URL."""
    fh = None
    if isinstance(source, (bytes, bytearray)):
        body, length = bytes(source), len(source)
    else:
        fh = open(source, "rb")
        body, length = fh, os.path.getsize(source)
    try:
        _cloud_http("POST", f"{_base()}/storage/v1/object/{STORAGE_BUCKET}/{urllib.parse.quote(path)}",
                    body=body, headers={"Content-Type": content_type}, length=length, timeout=600)
    finally:
        if fh:
            fh.close()
    return storage_url(path)


def storage_delete(path):
    _cloud_http("DELETE", f"{_base()}/storage/v1/object/{STORAGE_BUCKET}/{urllib.parse.quote(path)}")


def cloud_check():
    """Setup test. Returns [(what, ok, detail)]."""
    if not cloud_on():
        return [("Server", False, "SUPABASE_URL / SUPABASE_KEY are empty in main.py")]
    out = []
    try:
        cloud_rows("att_sessions", limit=1)
        cloud_rows("users_public", limit=1)
        cloud_rows("teams", limit=1)
        cloud_rows("project_messages", limit=1)
        out.append(("Database", True, "OK"))
    except CloudError as ex:
        out.append(("Database", False, str(ex)))
    try:
        p = f"_check/{secrets.token_hex(4)}.txt"
        storage_upload(p, b"ok", "text/plain")
        storage_delete(p)
        out.append(("File storage", True, "OK"))
    except CloudError as ex:
        out.append(("File storage", False, str(ex)))
    return out


def cloud_error_card(ex, retry):
    return ft.Column([ft.Text(str(ex), color="red", size=13),
                      ft.Button("Try again", on_click=lambda e: retry(), bgcolor=PURPLE, color=WHITE)],
                     spacing=8)


# ---------------------------------------------------------------- Accounts, tasks, schedule, announcements, photos
# Each function uses the online server when it is set up, and the phone's own database otherwise.
def cloud_insert_many(table, rows):
    _cloud_http("POST", f"{_base()}/rest/v1/{table}", body=json.dumps(rows).encode("utf-8"),
                headers={"Content-Type": "application/json", "Prefer": "return=minimal"})


def cloud_rpc(fn, args):
    """Call a function from supabase_setup.sql. Errors raised inside it come back as CloudError."""
    try:
        raw = _cloud_http("POST", f"{_base()}/rest/v1/rpc/{fn}", body=json.dumps(args).encode("utf-8"),
                          headers={"Content-Type": "application/json", "Accept": "application/json"})
    except CloudError as ex:
        m = re.search(r'"message"\s*:\s*"((?:[^"\\]|\\.)*)"', str(ex))
        if m and ex.code in (400, 409, 422):
            try:
                raise CloudError(json.loads('"' + m.group(1) + '"'), ex.code)
            except ValueError:
                pass
        raise
    return json.loads(raw) if raw and raw.strip() else None


def _user_dict(u):
    return {"student_id": u["student_id"], "name": u["name"], "role": u["role"], "grp": u["grp"],
            "photo": u.get("photo_url") or "", "theme": u.get("theme") or "light"}


_MIRROR = {"t": 0.0}


def mirror_users(force=False):
    """Copy the online list of people (names, photos, no passwords) into the phone's own users table,
    because teams, projects and chats still read names from it."""
    if not cloud_on() or (not force and time.time() - _MIRROR["t"] < 5):
        return
    if not force and time.time() < _NET["down_until"]:
        return
    try:
        rows = cloud_rows("users_public")
    except CloudError:
        _NET["down_until"] = time.time() + 10
        return
    _MIRROR["t"] = time.time()
    con = sqlite3.connect(DB_PATH, timeout=30)
    con.executemany("INSERT OR IGNORE INTO users(student_id,name,pw,role) VALUES (?,?,'',?)",
                    [(r["student_id"], r["name"], r["role"]) for r in rows])
    con.executemany("UPDATE users SET name=?, role=?, grp=?, photo=?, theme=? WHERE student_id=?",
                    [(r["name"], r["role"], r["grp"], r["photo_url"], r["theme"], r["student_id"])
                     for r in rows])
    con.commit()
    con.close()


def auth_login(sid, pw, role):
    if cloud_on():
        u = _user_dict(cloud_rpc("app_login", {"p_id": sid, "p_pw": pw, "p_role": role}))
        mirror_users(force=True)
        return u
    rows = query("SELECT * FROM users WHERE student_id=? AND role=?", (sid, role))
    if rows and check_pw(pw, rows[0]["pw"]):
        return rows[0]
    raise CloudError("Wrong ID or password")


def auth_register(sid, name, pw, role, grp, code):
    if cloud_on():
        u = _user_dict(cloud_rpc("app_register", {"p_id": sid, "p_name": name, "p_pw": pw,
                                                  "p_role": role, "p_grp": grp, "p_code": code}))
        mirror_users(force=True)
        return u
    if role == "admin" and code.strip().lower() != ADMIN_CODE.lower():
        raise CloudError("Wrong admin access code")
    if query("SELECT 1 FROM users WHERE student_id=?", (sid,)):
        raise CloudError("This ID is already registered")
    run("INSERT INTO users(student_id,name,pw,interests,role,grp) VALUES (?,?,?,'',?,?)",
        (sid, name, hash_pw(pw), role, grp if role == "student" else ""))
    return query("SELECT * FROM users WHERE student_id=?", (sid,))[0]


def user_update(user, name=None, grp=None, theme=None, photo=None):
    """Change the person's own profile (online and in the phone's copy) and refresh the user dict."""
    sid = user["student_id"]
    if cloud_on():
        args = {"p_id": sid}
        for key, val in (("p_name", name), ("p_grp", grp), ("p_theme", theme), ("p_photo_url", photo)):
            if val is not None:
                args[key] = val
        cloud_rpc("app_update_user", args)
    sets, vals = [], []
    for col, val in (("name", name), ("grp", grp), ("theme", theme), ("photo", photo)):
        if val is not None:
            sets.append(f"{col}=?")
            vals.append(val)
            user[col] = val
    if sets:
        run(f"UPDATE users SET {', '.join(sets)} WHERE student_id=?", (*vals, sid))


def _own_photo_path(url):
    prefix = storage_url("")
    return urllib.parse.unquote(url[len(prefix):]) if url and url.startswith(prefix) else None


def photo_set(user, data, filename):
    if not cloud_on():
        user_update(user, photo=base64.b64encode(data).decode())
        return
    types = {".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png",
             ".webp": "image/webp", ".gif": "image/gif"}
    ext = os.path.splitext(filename)[1].lower()
    ext = ext if ext in types else ".jpg"
    safe = re.sub(r"[^A-Za-z0-9_-]", "_", user["student_id"])
    old = _own_photo_path(user.get("photo"))
    url = storage_upload(f"avatars/{safe}_{secrets.token_hex(3)}{ext}", data, types[ext])
    user_update(user, photo=url)
    if old:
        try:
            storage_delete(old)
        except CloudError:
            pass


def photo_remove(user):
    old = _own_photo_path(user.get("photo"))
    user_update(user, photo="")
    if old:
        try:
            storage_delete(old)
        except CloudError:
            pass


def delete_used(sid):
    if cloud_on():
        try:
            return bool(cloud_rpc("app_delete_used", {"p_id": sid}))
        except CloudError:
            return False
    return bool(query("SELECT 1 FROM deleted_ids WHERE student_id=?", (sid,)))


def account_delete(sid, pw):
    """Checks the password and deletes the online account. The caller then cleans the phone's data."""
    if cloud_on():
        cloud_rpc("app_delete_user", {"p_id": sid, "p_pw": pw})
        return
    rows = query("SELECT pw FROM users WHERE student_id=?", (sid,))
    if not rows or not check_pw(pw, rows[0]["pw"]):
        raise CloudError("Wrong password")


def password_change(sid, old, new):
    if cloud_on():
        cloud_rpc("app_change_password", {"p_id": sid, "p_old": old, "p_new": new})
        return
    rows = query("SELECT pw FROM users WHERE student_id=?", (sid,))
    if not rows or not check_pw(old, rows[0]["pw"]):
        raise CloudError("Current password is wrong")
    run("UPDATE users SET pw=? WHERE student_id=?", (hash_pw(new), sid))


def student_ids(only=None):
    """IDs of registered students (or just [only] if that student exists)."""
    if cloud_on():
        p = {"role": "eq.student"}
        if only:
            p["student_id"] = "eq." + only
        return [r["student_id"] for r in cloud_rows("users_public", p)]
    if only:
        return [only] if query("SELECT 1 FROM users WHERE student_id=?", (only,)) else []
    return [u["student_id"] for u in query("SELECT student_id FROM users WHERE role='student'")]


def tasks_fetch(user):
    if cloud_on():
        rows = cloud_rows("tasks", {} if user["role"] == "admin"
                          else {"student_id": "eq." + user["student_id"]})
        names = {}
        if any(t.get("assigned_by") for t in rows):
            names = {r["student_id"]: r["name"] for r in cloud_rows("users_public", {"role": "eq.admin"})}
        for t in rows:
            t["admin_name"] = names.get(t.get("assigned_by"))
        return rows
    if user["role"] == "admin":
        return query(TASK_SELECT)
    return query(TASK_SELECT + " WHERE t.student_id=?", (user["student_id"],))


def task_set_done(tid):
    if cloud_on():
        cloud_update("tasks", {"id": f"eq.{tid}"}, {"done": True})
    else:
        run("UPDATE tasks SET done=1 WHERE id=?", (tid,))


def tasks_add(targets, title, course, due, assigned_by):
    if cloud_on():
        cloud_insert_many("tasks", [{"student_id": s, "title": title, "course": course, "due": due,
                                     "assigned_by": assigned_by} for s in targets])
        return
    for s in targets:
        run("INSERT INTO tasks(student_id,title,course,due,assigned_by) VALUES (?,?,?,?,?)",
            (s, title, course, due, assigned_by))


def schedule_fetch(group):
    if cloud_on():
        return cloud_rows("schedule", {"grp": "eq." + group})
    return query("SELECT id, day, time, course, room FROM schedule WHERE grp=?", (group,))


def schedule_add(day, tm, course, room, grp):
    if cloud_on():
        cloud_insert("schedule", {"day": day, "time": tm, "course": course, "room": room, "grp": grp})
    else:
        run("INSERT INTO schedule(day,time,course,room,grp) VALUES (?,?,?,?,?)",
            (day, tm, course, room, grp))


def schedule_delete(lid):
    if cloud_on():
        cloud_delete("schedule", {"id": f"eq.{lid}"})
    else:
        run("DELETE FROM schedule WHERE id=?", (lid,))


def announce_fetch():
    if cloud_on():
        return cloud_rows("announcements", order="id.desc")
    return query("SELECT * FROM announcements ORDER BY id DESC")


def announce_add(title, body, ts):
    if cloud_on():
        cloud_insert("announcements", {"title": title, "body": body, "ts": ts})
    else:
        run("INSERT INTO announcements(title,body,ts) VALUES (?,?,?)", (title, body, ts))


# ---------------------------------------------------------------- Attendance data (online or local)
def att_active():
    """Sessions the instructor keeps open, newest first."""
    if cloud_on():
        return cloud_rows("att_sessions", {"active": "eq.true"}, order="id.desc")
    return query("SELECT * FROM sessions WHERE active=1 ORDER BY id DESC")


def att_present_map(session_ids):
    """{session id: [{name, student_id, ts}]} for the given sessions."""
    out = {i: [] for i in session_ids}
    if not session_ids:
        return out
    if cloud_on():
        rows = cloud_rows("att_records", {"session_id": "in.(" + ",".join(map(str, session_ids)) + ")"},
                          order="id.asc")
        for r in rows:
            out[r["session_id"]].append({"name": r["student_name"], "student_id": r["student_id"],
                                         "ts": r["ts"]})
        return out
    for i in session_ids:
        out[i] = query("""SELECT u.name, a.student_id, a.ts FROM attendance a
                          LEFT JOIN users u ON u.student_id=a.student_id
                          WHERE a.session_id=? ORDER BY a.id""", (i,))
    return out


def att_recent(limit=100):
    if cloud_on():
        return [{"name": r["student_name"], "student_id": r["student_id"], "course": r["course"],
                 "ts": r["ts"]} for r in cloud_rows("att_records", order="id.desc", limit=limit)]
    return query("""SELECT u.name, a.student_id, a.course, a.ts FROM attendance a
                    LEFT JOIN users u ON u.student_id=a.student_id
                    ORDER BY a.id DESC LIMIT ?""", (limit,))


def att_has_active(label, lecture_id):
    if cloud_on():
        return bool(cloud_rows("att_sessions", {"course": "eq." + label, "active": "eq.true"}, limit=1))
    return bool(query("SELECT 1 FROM sessions WHERE lecture_id=? AND active=1", (lecture_id,)))


def att_start(label, lecture_id, created_by):
    if cloud_on():
        open_codes = {s["code"] for s in cloud_rows("att_sessions", {"active": "eq.true"})}
        code = secrets.token_hex(3).upper()
        while code in open_codes:
            code = secrets.token_hex(3).upper()
        cloud_insert("att_sessions", {"code": code, "course": label, "active": True,
                                      "created_by": created_by})
        return
    run("""INSERT INTO sessions(code,course,created,expires,lecture_id,active)
           VALUES (?,?,?,?,?,1)""",
        (secrets.token_hex(3).upper(), label, datetime.now().isoformat(),
         "9999-12-31T00:00:00", lecture_id))


def att_stop(session_id):
    if cloud_on():
        cloud_update("att_sessions", {"id": f"eq.{session_id}"}, {"active": False})
    else:
        run("UPDATE sessions SET active=0, expires=? WHERE id=?",
            (datetime.now().isoformat(), session_id))


def att_find(code):
    """Newest session with this code, or None."""
    if not code:
        return None
    if cloud_on():
        rows = cloud_rows("att_sessions", {"code": "eq." + code}, order="id.desc", limit=1)
    else:
        rows = query("SELECT * FROM sessions WHERE code=? ORDER BY id DESC LIMIT 1", (code,))
    return rows[0] if rows else None


def att_mark(user, sess):
    """Record attendance. Returns True, or False if the student was already marked."""
    ts = datetime.now().strftime("%Y-%m-%d %H:%M")
    if cloud_on():
        try:
            cloud_insert("att_records", {"session_id": sess["id"], "student_id": user["student_id"],
                                         "student_name": user["name"], "course": sess["course"], "ts": ts})
            return True
        except CloudError as ex:
            if ex.code == 409:          # unique (session, student): already marked
                return False
            raise
    if query("SELECT 1 FROM attendance WHERE student_id=? AND session_id=?",
             (user["student_id"], sess["id"])):
        return False
    run("INSERT INTO attendance(student_id,session_id,course,ts) VALUES (?,?,?,?)",
        (user["student_id"], sess["id"], sess["course"], ts))
    return True


def att_mine(student_id):
    if cloud_on():
        return cloud_rows("att_records", {"student_id": "eq." + student_id}, order="id.desc")
    return query("SELECT course, ts FROM attendance WHERE student_id=? ORDER BY id DESC", (student_id,))


# ---------------------------------------------------------------- Attendance (QR session)
def attendance_view(user):
    is_admin = user["role"] == "admin"
    holder = ft.Container()
    mode = ft.Text("Online: shared with every phone" if cloud_on()
                   else "Offline mode: this phone only (set up the online server to share)",
                   size=12, color=GREEN if cloud_on() else MUTED)

    def small_card(*lines):
        return ft.Container(content=ft.Column(list(lines), spacing=2), bgcolor=FIELD,
                            border_radius=10, padding=12)

    def fail(ex, retry, update):
        holder.content = ft.Column([mode, cloud_error_card(ex, retry)], spacing=8)
        if update:
            holder.update()

    # ---------------- instructor
    def show_admin(note="", ok=True, update=True):
        lectures, options = lecture_options()
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        try:
            active = att_active()
            present = att_present_map([s["id"] for s in active])
            recs = att_recent(100)
        except CloudError as ex:
            fail(ex, lambda: show_admin(), update)
            return
        controls = [mode, msg, ft.Text("Active sessions", weight=ft.FontWeight.BOLD)]

        def stop(sid):
            try:
                att_stop(sid)
            except CloudError as ex:
                show_admin(note=str(ex), ok=False)
                return
            show_admin(note="Session stopped. The QR no longer works.")

        for s in active:
            who = present.get(s["id"], [])
            names = [ft.Text(f"{w['name'] or w['student_id']}  ·  {w['student_id']}  ·  {(w['ts'] or '')[11:16]}",
                             size=13) for w in who] or \
                    [ft.Text("Nobody has scanned yet", size=13, color=MUTED)]
            controls.append(ft.Container(
                bgcolor=FIELD, border_radius=12, padding=14,
                content=ft.Column([
                    ft.Text(s["course"], weight=ft.FontWeight.BOLD),
                    ft.Row([qr_image(f"UPSKILL:{s['code']}")], alignment=ft.MainAxisAlignment.CENTER),
                    ft.Text(f"Code: {s['code']}", size=24, weight=ft.FontWeight.BOLD, color=ACCENT,
                            text_align=ft.TextAlign.CENTER),
                    ft.Text(f"Present: {len(who)}", weight=ft.FontWeight.BOLD)] + names + [
                    ft.Row([ft.Button("Refresh list", on_click=lambda e: show_admin(),
                                      bgcolor=PURPLE, color=WHITE),
                            ft.Button("Stop session", on_click=lambda e, sid=s["id"]: stop(sid),
                                      bgcolor="red", color=WHITE)], spacing=8, wrap=True)],
                    spacing=8)))
        if not active:
            controls.append(ft.Text("No active session", color=MUTED))

        controls += [ft.Divider(), ft.Text("Start a session", weight=ft.FontWeight.BOLD)]
        pick = ft.Dropdown(label="Lecture", options=options)

        def start(e):
            if not pick.value:
                msg.value, msg.color = "Choose a lecture", "red"
                msg.update()
                return
            lec = next(l for l in lectures if str(l["id"]) == pick.value)
            try:
                if att_has_active(lecture_label(lec), lec["id"]):
                    msg.value, msg.color = "This lecture already has an active session", "red"
                    msg.update()
                    return
                att_start(lecture_label(lec), lec["id"], user["student_id"])
            except CloudError as ex:
                show_admin(note=str(ex), ok=False)
                return
            show_admin(note="Session started. Show the QR to the students.")

        if lectures:
            controls += [pick, action_button("Start session", start)]
        else:
            controls.append(ft.Text("Create a lecture first in the Summarized Lecture tab.",
                                    size=13, color=MUTED))

        controls += [ft.Divider(), ft.Text("Attendance records", weight=ft.FontWeight.BOLD)]
        controls += [small_card(ft.Text(f"{r['name'] or r['student_id']}  ·  {r['student_id']}"),
                                ft.Text(f"{r['course']}  ·  {r['ts']}", size=12, color=MUTED))
                     for r in recs] or [ft.Text("No records yet", color=MUTED)]
        holder.content = ft.Column(controls, spacing=10)
        if update:
            holder.update()

    # ---------------- student
    def show_student(note="", ok=True, update=True):
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        code_f = ft.TextField(label="Enter the code shown under the QR")

        def submit(e):
            code = code_f.value.strip().split(":")[-1].strip().upper()
            try:
                sess = att_find(code)
                if not sess:
                    show_student(note="Invalid code", ok=False)
                elif not sess["active"]:
                    show_student(note="This session is closed", ok=False)
                elif att_mark(user, sess):
                    show_student(note=f"Attendance recorded for {sess['course']}")
                else:
                    show_student(note="You are already marked present in this session")
            except CloudError as ex:
                show_student(note=str(ex), ok=False)

        try:
            mine = att_mine(user["student_id"])
        except CloudError as ex:
            fail(ex, lambda: show_student(), update)
            return
        controls = [mode, ft.Text("Mark your attendance", weight=ft.FontWeight.BOLD),
                    ft.Text("Type the code printed under the instructor's QR. "
                            "Each student can use it once.", size=13, color=MUTED),
                    code_f, action_button("Submit attendance", submit), msg, ft.Divider(),
                    ft.Text("My attendance", weight=ft.FontWeight.BOLD)]
        controls += [small_card(ft.Text(r["course"]), ft.Text(r["ts"], size=12, color=MUTED))
                     for r in mine] or [ft.Text("Nothing yet", color=MUTED)]
        holder.content = ft.Column(controls, spacing=10)
        if update:
            holder.update()

    if is_admin:
        show_admin(update=False)
    else:
        show_student(update=False)
    return holder


# ---------------------------------------------------------------- Summarized lecture (PDF / video)
def summary_view(user, page):
    is_admin = user["role"] == "admin"
    holder = ft.Container()

    def show_list(note="", ok=True, update=True):
        lectures = query("SELECT * FROM lectures ORDER BY id DESC")
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        controls = [ft.Text("Lectures", size=18, weight=ft.FontWeight.BOLD), msg]
        for l in lectures:
            tags = []
            if l["video_path"]:
                tags.append(ft.Icon(ft.Icons.PLAY_CIRCLE, size=18, color=ACCENT))
            if l["pdf_path"]:
                tags.append(ft.Icon(ft.Icons.PICTURE_AS_PDF, size=18, color=ACCENT))
            controls.append(ft.Container(
                bgcolor=FIELD, border_radius=10, padding=12,
                on_click=lambda e, lid=l["id"]: show_lecture(lid),
                content=ft.Row([
                    ft.Column([ft.Text(l["title"], weight=ft.FontWeight.BOLD),
                               ft.Text(f"{l['course']}  ·  {l['date']}", size=12, color=MUTED)],
                              spacing=2, expand=True)] + tags + [ft.Icon(ft.Icons.CHEVRON_RIGHT)])))
        if not lectures:
            controls.append(ft.Text("No lectures yet", color=MUTED))

        if is_admin:
            course_f = ft.TextField(label="Course")
            title_f = ft.TextField(label="Lecture title")

            def add_lecture(e):
                if not (course_f.value.strip() and title_f.value.strip()):
                    msg.value, msg.color = "Enter the course and the lecture title", "red"
                    msg.update()
                    return
                lid = run("INSERT INTO lectures(course,title,date,created_by) VALUES (?,?,?,?)",
                          (course_f.value.strip(), title_f.value.strip(),
                           datetime.now().strftime("%Y-%m-%d"), user["student_id"]))
                show_lecture(lid, note="Lecture created. Upload a PDF, a video, or both.")

            controls += [ft.Divider(), ft.Text("New lecture", weight=ft.FontWeight.BOLD),
                         course_f, title_f, action_button("Create lecture", add_lecture)]
        holder.content = ft.Column(controls, spacing=10)
        if update:
            holder.update()

    def show_lecture(lid, note="", ok=True, confirm_delete=False):
        rows = query("SELECT * FROM lectures WHERE id=?", (lid,))
        if not rows:
            show_list()
            return
        lec = rows[0]
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        has_pdf = file_ok(lec["pdf_path"])
        has_video = file_ok(lec["video_path"])
        controls = [
            ft.Row([ft.IconButton(icon=ft.Icons.ARROW_BACK, on_click=lambda e: show_list()),
                    ft.Column([ft.Text(lec["title"], size=18, weight=ft.FontWeight.BOLD),
                               ft.Text(f"{lec['course']}  ·  {lec['date']}", size=12, color=MUTED)],
                              spacing=2, expand=True)]),
            msg]

        parts = ([("Video", "video")] if has_video else []) + ([("PDF", "pdf")] if has_pdf else [])
        viewer = ft.Container()
        tab_row = ft.Row(spacing=8)

        def set_part(kind, update=True):
            if kind == "video":
                viewer.content = video_player(lec["video_path"])
            else:
                viewer.content = pdf_viewer(page, lec["pdf_path"], lec["pdf_name"])
            tab_row.controls = [
                ft.Button(n, on_click=lambda e, k=k: set_part(k),
                          bgcolor=PURPLE if k == kind else FIELD,
                          color=WHITE if k == kind else ACCENT) for n, k in parts]
            if update:
                tab_row.update()
                viewer.update()

        if parts:
            set_part(parts[0][1], update=False)
            if len(parts) > 1:
                controls.append(tab_row)
            controls.append(viewer)
        else:
            controls.append(ft.Text("No material uploaded yet", color=MUTED))

        if is_admin:
            async def do_upload(kind):
                is_pdf = kind == "pdf"
                try:
                    res = await pick_to_disk(
                        page, ["pdf"] if is_pdf else VIDEO_EXT,
                        os.path.join(LECT_DIR, f"{lid}_{kind}_{secrets.token_hex(3)}"),
                        MAX_PDF if is_pdf else MAX_VIDEO)
                    if not res:
                        return
                    name, size, dest = res
                    dest = await asyncio.to_thread(publish_file, dest,
                                                   f"lectures/{lid}_{kind}_{secrets.token_hex(3)}")
                    remove_file(lec["pdf_path"] if is_pdf else lec["video_path"])
                    run(f"UPDATE lectures SET {kind}_name=?, {kind}_path=?, {kind}_size=? WHERE id=?",
                        (name, dest, size, lid))
                    show_lecture(lid, note="PDF uploaded" if is_pdf else "Video uploaded")
                except (ValueError, CloudError) as ex:
                    show_lecture(lid, note=str(ex), ok=False)
                except Exception as ex:
                    show_lecture(lid, note=f"Could not open the file: {ex}", ok=False)

            async def upload_pdf(e):
                await do_upload("pdf")

            async def upload_video(e):
                await do_upload("video")

            def remove_part(kind):
                remove_file(lec[f"{kind}_path"])
                run(f"UPDATE lectures SET {kind}_name='', {kind}_path='', {kind}_size=0 WHERE id=?", (lid,))
                show_lecture(lid, note="Removed")

            def delete_this(e):
                if not confirm_delete:
                    show_lecture(lid, confirm_delete=True)
                    return
                delete_lecture(lid)
                show_list(note="Lecture deleted")

            controls += [
                ft.Divider(),
                ft.Text("Materials", weight=ft.FontWeight.BOLD),
                ft.Text(f"PDF: {lec['pdf_name']}  ·  {fmt_size(lec['pdf_size'])}" if has_pdf
                        else "No PDF yet", size=12, color=MUTED),
                ft.Row([ft.Button("Replace PDF" if has_pdf else "Upload PDF", on_click=upload_pdf,
                                  bgcolor=GREEN, color=INK),
                        ft.TextButton("Remove PDF", on_click=lambda e: remove_part("pdf"))
                        if has_pdf else ft.Container()], wrap=True),
                ft.Text(f"Video: {lec['video_name']}  ·  {fmt_size(lec['video_size'])}" if has_video
                        else f"No video yet (max {fmt_size(MAX_VIDEO)}, about 20 minutes)",
                        size=12, color=MUTED),
                ft.Row([ft.Button("Replace video" if has_video else "Upload video",
                                  on_click=upload_video, bgcolor=GREEN, color=INK),
                        ft.TextButton("Remove video", on_click=lambda e: remove_part("video"))
                        if has_video else ft.Container()], wrap=True),
                ft.Divider(),
                ft.Button("Tap again to delete this lecture" if confirm_delete else "Delete this lecture",
                          on_click=delete_this, bgcolor="red", color=WHITE)]
        holder.content = ft.Column(controls, spacing=10)
        holder.update()

    show_list(update=False)
    return holder


# ---------------------------------------------------------------- Quick quiz (written by the instructor)
def quiz_status(q):
    return "Closed" if q["closed"] else ("Open" if q["published"] else "Draft")


QUIZ_LIST_SQL = """SELECT q.*, l.course, l.title AS ltitle,
                   (SELECT COUNT(*) FROM quiz_questions k WHERE k.quiz_id=q.id) AS nq,
                   (SELECT COUNT(*) FROM quiz_attempts a WHERE a.quiz_id=q.id) AS na
                   FROM quizzes q LEFT JOIN lectures l ON l.id=q.lecture_id"""


def quiz_view(user):
    is_admin = user["role"] == "admin"
    sid = user["student_id"]
    holder = ft.Container()

    def put(controls, update):
        holder.content = ft.Column(controls, spacing=10)
        if update:
            holder.update()

    def back_row(title, on_back):
        return ft.Row([ft.IconButton(icon=ft.Icons.ARROW_BACK, on_click=lambda e: on_back()),
                       ft.Text(title, size=18, weight=ft.FontWeight.BOLD, expand=True)])

    def card_box(content, on_click=None):
        return ft.Container(content=content, bgcolor=FIELD, border_radius=10, padding=12,
                            on_click=on_click)

    # ---------------------------------------------------------------- instructor
    def admin_list(note="", ok=True, update=True):
        lectures, options = lecture_options()
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        controls = [ft.Text("Quizzes", size=18, weight=ft.FontWeight.BOLD), msg]
        for q in query(QUIZ_LIST_SQL + " ORDER BY q.id DESC"):
            controls.append(card_box(
                ft.Row([ft.Column([
                    ft.Text(q["title"], weight=ft.FontWeight.BOLD),
                    ft.Text(f"{q['course']}  ·  {q['ltitle']}", size=12, color=MUTED),
                    ft.Text(f"{quiz_status(q)}  ·  {q['nq']} questions  ·  {q['na']} submitted",
                            size=12, color=MUTED)], spacing=2, expand=True),
                    ft.Icon(ft.Icons.CHEVRON_RIGHT)]),
                on_click=lambda e, qid=q["id"]: admin_quiz(qid)))
        if len(controls) == 2:
            controls.append(ft.Text("No quizzes yet", color=MUTED))

        pick = ft.Dropdown(label="Lecture", options=options)
        title_f = ft.TextField(label="Quiz title")

        def create(e):
            if not pick.value or not title_f.value.strip():
                msg.value, msg.color = "Choose a lecture and enter a title", "red"
                msg.update()
                return
            qid = run("INSERT INTO quizzes(lecture_id,title,created_by,ts) VALUES (?,?,?,?)",
                      (int(pick.value), title_f.value.strip(), sid,
                       datetime.now().strftime("%Y-%m-%d %H:%M")))
            admin_quiz(qid, note=f"Quiz created. Add {MIN_Q} to {MAX_Q} questions.")

        controls += [ft.Divider(), ft.Text("New quiz", weight=ft.FontWeight.BOLD)]
        if lectures:
            controls += [pick, title_f, action_button("Create quiz", create)]
        else:
            controls.append(ft.Text("Create a lecture first in the Summarized Lecture tab.",
                                    size=13, color=MUTED))
        put(controls, update)

    def admin_quiz(qid, note="", ok=True, edit_id=None, confirm_delete=False):
        rows = query("SELECT * FROM quizzes WHERE id=?", (qid,))
        if not rows:
            admin_list()
            return
        quiz = rows[0]
        qs = query("SELECT * FROM quiz_questions WHERE quiz_id=? ORDER BY pos, id", (qid,))
        attempts = query("""SELECT a.*, u.name FROM quiz_attempts a
                            LEFT JOIN users u ON u.student_id=a.student_id
                            WHERE a.quiz_id=? ORDER BY a.id""", (qid,))
        editable = not attempts
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        controls = [back_row(quiz["title"], admin_list), msg,
                    ft.Text(f"Status: {quiz_status(quiz)}  ·  {len(qs)} questions "
                            f"(needs {MIN_Q} to {MAX_Q})", size=13, color=MUTED)]
        if not editable:
            controls.append(ft.Text("Students already submitted, so the questions are locked.",
                                    size=12, color=MUTED))

        def delete_q(question_id):
            run("DELETE FROM quiz_questions WHERE id=?", (question_id,))
            admin_quiz(qid, note="Question deleted")

        for i, q in enumerate(qs):
            lines = [ft.Text(f"{i + 1}. {q['text']}", weight=ft.FontWeight.BOLD)]
            lines += [ft.Text(("✓ " if k == q["correct"] else "• ") + q[f"o{k + 1}"], size=13,
                              color=GREEN if k == q["correct"] else None) for k in range(4)]
            row = [ft.Column(lines, spacing=2, expand=True)]
            if editable:
                row += [ft.IconButton(icon=ft.Icons.EDIT, icon_color=ACCENT,
                                      on_click=lambda e, i=q["id"]: admin_quiz(qid, edit_id=i)),
                        ft.IconButton(icon=ft.Icons.DELETE, icon_color="red",
                                      on_click=lambda e, i=q["id"]: delete_q(i))]
            controls.append(card_box(ft.Row(row)))

        editing = next((q for q in qs if q["id"] == edit_id), None)
        if editable and (editing or len(qs) < MAX_Q):
            q_f = ft.TextField(label="Question", multiline=True, min_lines=2,
                               value=editing["text"] if editing else "")
            o_f = [ft.TextField(label=f"Option {k + 1}",
                                value=editing[f"o{k + 1}"] if editing else "") for k in range(4)]
            c_f = ft.Dropdown(label="Correct answer",
                              value=str(editing["correct"] + 1) if editing else "1",
                              options=[ft.DropdownOption(str(k)) for k in range(1, 5)])

            def save_q(e):
                if not q_f.value.strip() or not all(o.value.strip() for o in o_f):
                    msg.value, msg.color = "Fill the question and all 4 options", "red"
                    msg.update()
                    return
                vals = [q_f.value.strip()] + [o.value.strip() for o in o_f] + [int(c_f.value) - 1]
                if editing:
                    run("UPDATE quiz_questions SET text=?, o1=?, o2=?, o3=?, o4=?, correct=? WHERE id=?",
                        (*vals, editing["id"]))
                    admin_quiz(qid, note="Question updated")
                else:
                    run("""INSERT INTO quiz_questions(quiz_id,pos,text,o1,o2,o3,o4,correct)
                           VALUES (?,?,?,?,?,?,?,?)""", (qid, len(qs) + 1, *vals))
                    admin_quiz(qid, note=f"Question {len(qs) + 1} added")

            controls += [ft.Divider(),
                         ft.Text("Edit question" if editing else "Add a question",
                                 weight=ft.FontWeight.BOLD),
                         q_f] + o_f + [c_f,
                         action_button("Save changes" if editing else "Add question", save_q)]
            if editing:
                controls.append(ft.TextButton("Cancel", on_click=lambda e: admin_quiz(qid)))
        elif editable:
            controls.append(ft.Text(f"Maximum of {MAX_Q} questions reached", size=13, color=MUTED))

        def set_state(published, closed, text):
            run("UPDATE quizzes SET published=?, closed=? WHERE id=?", (published, closed, qid))
            admin_quiz(qid, note=text)

        def publish(e):
            if not MIN_Q <= len(qs) <= MAX_Q:
                msg.value, msg.color = f"A quiz needs {MIN_Q} to {MAX_Q} questions before publishing", "red"
                msg.update()
                return
            set_state(1, 0, "Quiz published. Students can take it now.")

        controls.append(ft.Divider())
        if quiz["closed"]:
            controls.append(ft.Button("Reopen quiz", on_click=lambda e: set_state(1, 0, "Quiz reopened"),
                                      bgcolor=GREEN, color=INK))
        elif quiz["published"]:
            controls.append(ft.Button("Close quiz", on_click=lambda e: set_state(1, 1, "Quiz closed"),
                                      bgcolor=PURPLE, color=WHITE))
        else:
            controls.append(ft.Button("Publish quiz", on_click=publish, bgcolor=GREEN, color=INK))

        if attempts:
            total = attempts[0]["total"]
            avg = sum(a["score"] for a in attempts) / len(attempts)
            controls += [ft.Divider(), ft.Text("Results", weight=ft.FontWeight.BOLD),
                         ft.Text(f"Class average: {avg:.1f} / {total}  ·  {len(attempts)} submitted",
                                 color=ACCENT)]
            controls += [card_box(ft.Column([
                ft.Text(f"{a['name'] or a['student_id']}  ·  {a['student_id']}"),
                ft.Text(f"{a['score']} / {a['total']}  ·  {a['ts']}", size=12, color=MUTED)],
                spacing=2)) for a in attempts]

        def delete_this(e):
            if not confirm_delete:
                admin_quiz(qid, confirm_delete=True)
                return
            delete_quiz(qid)
            admin_list(note="Quiz deleted")

        controls.append(ft.Button("Tap again to delete this quiz" if confirm_delete else "Delete this quiz",
                                  on_click=delete_this, bgcolor="red", color=WHITE))
        put(controls, True)

    # ---------------------------------------------------------------- student
    def student_list(note="", ok=True, update=True):
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        done = {a["quiz_id"]: a for a in
                query("SELECT * FROM quiz_attempts WHERE student_id=?", (sid,))}
        controls = [ft.Text("Quizzes", size=18, weight=ft.FontWeight.BOLD), msg]
        for q in query(QUIZ_LIST_SQL + " WHERE q.published=1 ORDER BY q.id DESC"):
            a = done.get(q["id"])
            if a:
                right = ft.Text(f"{a['score']} / {a['total']}", weight=ft.FontWeight.BOLD, color=ACCENT)
                click = lambda e, qid=q["id"]: student_result(qid)
            elif q["closed"]:
                right, click = ft.Text("Closed", color=MUTED), None
            else:
                right = ft.Text("Start", weight=ft.FontWeight.BOLD, color=ACCENT)
                click = lambda e, qid=q["id"]: take_quiz(qid)
            controls.append(card_box(
                ft.Row([ft.Column([
                    ft.Text(q["title"], weight=ft.FontWeight.BOLD),
                    ft.Text(f"{q['course']}  ·  {q['ltitle']}  ·  {q['nq']} questions",
                            size=12, color=MUTED)], spacing=2, expand=True), right]),
                on_click=click))
        if len(controls) == 2:
            controls.append(ft.Text("No quizzes available yet", color=MUTED))
        put(controls, update)

    def take_quiz(qid):
        rows = query("SELECT * FROM quizzes WHERE id=? AND published=1", (qid,))
        if not rows or rows[0]["closed"]:
            student_list(note="This quiz is closed", ok=False)
            return
        if query("SELECT 1 FROM quiz_attempts WHERE quiz_id=? AND student_id=?", (qid, sid)):
            student_result(qid)
            return
        qs = query("SELECT * FROM quiz_questions WHERE quiz_id=? ORDER BY pos, id", (qid,))
        if not qs:
            student_list(note="This quiz has no questions yet", ok=False)
            return
        n = len(qs)
        ans = [None] * n

        def show_q(i, update=True):
            q = qs[i]

            def pick(e):
                ans[i] = int(e.control.value)

            group = ft.RadioGroup(
                value=None if ans[i] is None else str(ans[i]), on_change=pick,
                content=ft.Column([ft.Radio(value=str(k), label=q[f"o{k + 1}"]) for k in range(4)]))

            def prev(e):
                show_q(i - 1)

            def nxt(e):
                show_q(i + 1) if i < n - 1 else show_summary()

            put([ft.ProgressBar(value=(i + 1) / n, color=GREEN),
                 ft.Text(f"Question {i + 1} of {n}", size=13, color=MUTED),
                 ft.Text(q["text"], size=17, weight=ft.FontWeight.BOLD),
                 group,
                 ft.Row([ft.Button("Previous", on_click=prev, disabled=(i == 0),
                                   bgcolor=FIELD, color=ACCENT),
                         ft.Button("Next" if i < n - 1 else "Finish", on_click=nxt,
                                   bgcolor=PURPLE, color=WHITE)], spacing=10)], update)

        def show_summary():
            missing = sum(1 for a in ans if a is None)
            rows_ = []
            for i, q in enumerate(qs):
                right = (ft.Icon(ft.Icons.CHECK_CIRCLE, color=GREEN) if ans[i] is not None
                         else ft.Text("Not answered", color="red", size=12))
                short = q["text"] if len(q["text"]) <= 60 else q["text"][:57] + "..."
                rows_.append(card_box(ft.Row([ft.Text(f"{i + 1}. {short}", expand=True), right]),
                                      on_click=lambda e, i=i: show_q(i)))

            def submit(e):
                score = sum(1 for i, q in enumerate(qs) if ans[i] == q["correct"])
                run("""INSERT INTO quiz_attempts(quiz_id,student_id,answers,score,total,ts)
                       VALUES (?,?,?,?,?,?)""",
                    (qid, sid, json.dumps(ans), score, n, datetime.now().strftime("%Y-%m-%d %H:%M")))
                student_result(qid)

            put([ft.Text("Review before you submit", size=18, weight=ft.FontWeight.BOLD),
                 ft.Text(f"You left {missing} question(s) unanswered. Tap a question to go back to it."
                         if missing else "All questions are answered.",
                         size=13, color="red" if missing else GREEN)] + rows_ + [
                 action_button("Submit answers", submit),
                 ft.TextButton("Back to the questions", on_click=lambda e: show_q(n - 1))], True)

        show_q(0)

    def student_result(qid):
        found = query("SELECT * FROM quiz_attempts WHERE quiz_id=? AND student_id=?", (qid, sid))
        if not found:
            student_list()
            return
        a = found[0]
        qs = query("SELECT * FROM quiz_questions WHERE quiz_id=? ORDER BY pos, id", (qid,))
        answers = json.loads(a["answers"])
        controls = [back_row("Result", student_list),
                    ft.Text(f"Score: {a['score']} / {a['total']}", size=28,
                            weight=ft.FontWeight.BOLD, color=ACCENT)]
        for i, q in enumerate(qs):
            mine = answers[i] if i < len(answers) else None
            right = mine == q["correct"]
            lines = [ft.Text(f"{i + 1}. {q['text']}", weight=ft.FontWeight.BOLD),
                     ft.Text("Your answer: " + (q[f"o{mine + 1}"] if mine is not None else "not answered"),
                             size=13, color=GREEN if right else "red")]
            if not right:
                lines.append(ft.Text("Correct answer: " + q[f"o{q['correct'] + 1}"], size=13, color=GREEN))
            controls.append(card_box(ft.Column(lines, spacing=2)))
        put(controls, True)

    if is_admin:
        admin_list(update=False)
    else:
        student_list(update=False)
    return holder


# ---------------------------------------------------------------- Lecture slides
def slides_view(user, page):
    is_admin = user["role"] == "admin"
    holder = ft.Container()

    def show_courses(update=True, note="", ok=True):
        rows = query("""SELECT c.id, c.name,
                        (SELECT COUNT(*) FROM slides s WHERE s.course_id=c.id) AS n
                        FROM courses c ORDER BY c.name""")
        cards = [ft.Container(
            content=ft.Row([ft.Column([ft.Text(r["name"], weight=ft.FontWeight.BOLD),
                                       ft.Text(f"{r['n']} file(s)", size=12, color=MUTED)],
                                      spacing=2, expand=True),
                            ft.Icon(ft.Icons.CHEVRON_RIGHT)]),
            bgcolor=FIELD, border_radius=10, padding=12,
            on_click=lambda e, cid=r["id"]: show_course(cid)) for r in rows]
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        controls = [ft.Text("Lecture slides", size=18, weight=ft.FontWeight.BOLD)]
        controls += cards or [ft.Text("No courses yet", color=MUTED)]
        if is_admin:
            name_f = ft.TextField(label="New course name")

            def add_course(e):
                n = name_f.value.strip()
                if not n:
                    msg.value, msg.color = "Enter the course name", "red"
                    msg.update()
                elif query("SELECT 1 FROM courses WHERE name=?", (n,)):
                    msg.value, msg.color = "This course already exists", "red"
                    msg.update()
                else:
                    run("INSERT INTO courses(name,created_by) VALUES (?,?)", (n, user["student_id"]))
                    show_courses(note=f"Course “{n}” added")

            controls += [ft.Divider(), name_f, action_button("Add course", add_course)]
        controls.append(msg)
        holder.content = ft.Column(controls, spacing=10)
        if update:
            holder.update()

    def show_course(cid, note="", ok=True, confirm_delete=False):
        course = query("SELECT * FROM courses WHERE id=?", (cid,))
        if not course:
            show_courses()
            return
        course = course[0]
        slides = query("""SELECT s.id, s.title, s.filename, s.size, s.ts, u.name AS admin_name
                          FROM slides s LEFT JOIN users u ON u.student_id=s.uploaded_by
                          WHERE s.course_id=? ORDER BY s.id DESC""", (cid,))
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")

        def say(text, good=True):
            msg.value = text
            msg.color = GREEN if good else "red"
            msg.update()

        async def download(e, sid):
            row = query("SELECT filename, data FROM slides WHERE id=?", (sid,))
            if not row:
                return
            try:
                raw = await asyncio.to_thread(slide_bytes, row[0]["data"])
            except CloudError as ex:
                say(str(ex), False)
                return
            name = row[0]["filename"]
            try:
                path = await get_picker(page).save_file(file_name=name, src_bytes=raw)
                if path and not os.path.exists(path):
                    with open(path, "wb") as fh:
                        fh.write(raw)
                if path:
                    say(f"Saved: {path}")
            except Exception:
                try:
                    folder = os.path.join(DATA_DIR, "downloads")
                    os.makedirs(folder, exist_ok=True)
                    path = os.path.join(folder, name)
                    with open(path, "wb") as fh:
                        fh.write(raw)
                    say(f"Saved in the app folder: {path}")
                except Exception as ex:
                    say(f"Could not save the file: {ex}", False)

        def delete_slide(sid):
            for r in query("SELECT data FROM slides WHERE id=?", (sid,)):
                if is_url(r["data"]):
                    remove_file(r["data"])
            run("DELETE FROM slides WHERE id=?", (sid,))
            show_course(cid, note="File removed")

        def slide_card(s):
            info = ft.Column([
                ft.Text(s["title"], weight=ft.FontWeight.BOLD),
                ft.Text(f"{s['filename']}  ·  {fmt_size(s['size'])}", size=12, color=MUTED),
                ft.Text(f"Uploaded by {s['admin_name'] or 'an instructor'}  ·  {s['ts']}",
                        size=12, color=MUTED)], spacing=2, expand=True)
            buttons = [ft.IconButton(icon=ft.Icons.DOWNLOAD, icon_color=ACCENT, tooltip="Download",
                                     on_click=lambda e, sid=s["id"]: download(e, sid))]
            if is_admin:
                buttons.append(ft.IconButton(icon=ft.Icons.DELETE, icon_color="red",
                                             tooltip="Remove file",
                                             on_click=lambda e, sid=s["id"]: delete_slide(sid)))
            return ft.Container(content=ft.Row([info] + buttons), bgcolor=FIELD,
                                border_radius=10, padding=12)

        controls = [
            ft.Row([ft.IconButton(icon=ft.Icons.ARROW_BACK, on_click=lambda e: show_courses()),
                    ft.Text(course["name"], size=18, weight=ft.FontWeight.BOLD, expand=True)]),
            msg]
        controls += [slide_card(s) for s in slides] or [ft.Text("No slides uploaded yet", color=MUTED)]

        if is_admin:
            title_f = ft.TextField(label="Title (optional)")

            async def upload(e):
                try:
                    res = await pick_file(page, ["pdf", "ppt", "pptx"])
                    if not res:
                        return
                    fname, data = res
                    if not data:
                        say("Could not read this file", False)
                        return
                    if len(data) > 10_000_000:
                        say("File is too large (max 10 MB)", False)
                        return
                    stored = await asyncio.to_thread(slide_store, data, fname, cid)
                    run("""INSERT INTO slides(course_id,title,filename,size,data,uploaded_by,ts)
                           VALUES (?,?,?,?,?,?,?)""",
                        (cid, title_f.value.strip() or fname, fname, len(data),
                         stored, user["student_id"],
                         datetime.now().strftime("%Y-%m-%d %H:%M")))
                    show_course(cid, note="Slides uploaded")
                except Exception as ex:
                    say(f"Could not open the file: {ex}", False)

            def delete_course(e):
                if not confirm_delete:
                    show_course(cid, confirm_delete=True)
                    return
                for r in query("SELECT data FROM slides WHERE course_id=?", (cid,)):
                    if is_url(r["data"]):
                        remove_file(r["data"])
                run("DELETE FROM slides WHERE course_id=?", (cid,))
                run("DELETE FROM courses WHERE id=?", (cid,))
                show_courses(note="Course deleted")

            controls += [ft.Divider(), ft.Text("Upload slides (PDF or PowerPoint)", weight=ft.FontWeight.BOLD),
                         title_f, ft.Button("Choose file and upload", on_click=upload,
                                            bgcolor=GREEN, color=INK, height=42),
                         ft.Button("Tap again to delete this course and its files" if confirm_delete
                                   else "Delete this course", on_click=delete_course,
                                   bgcolor="red", color=WHITE)]
        holder.content = ft.Column(controls, spacing=10)
        holder.update()

    show_courses(update=False)
    return holder


def academic_view(user, page):
    names = ["Attendance", "Summarized Lecture", "Quick Quiz", "Lecture Slides"]
    builders = {"Attendance": lambda: attendance_view(user),
                "Summarized Lecture": lambda: summary_view(user, page),
                "Quick Quiz": lambda: quiz_view(user),
                "Lecture Slides": lambda: slides_view(user, page)}
    content = ft.Container()
    tab_row = ft.Row(scroll=ft.ScrollMode.AUTO, spacing=8)

    def select(name, update=True):
        content.content = builders[name]()
        tab_row.controls = [
            ft.Button(n, on_click=lambda e, n=n: select(n),
                      bgcolor=PURPLE if n == name else FIELD,
                      color=WHITE if n == name else ACCENT)
            for n in names]
        if update:
            tab_row.update()
            content.update()

    select("Attendance", update=False)
    return ft.Column([ft.Text("Academic", size=26, weight=ft.FontWeight.BOLD), tab_row, content],
                     spacing=12)


# ======================================================================
#  ACTIVITIES PAGE (Individual, Team, Suggestions)
# ======================================================================
KIND_NAME = {"individual": "Individual", "team": "Team"}
STATUS_COLOR = {"pending": "#E8A317", "approved": GREEN, "rejected": "red"}


def valid_date(s):
    try:
        datetime.strptime((s or "").strip(), "%Y-%m-%d")
        return True
    except ValueError:
        return False


def delete_team(tid):
    run("DELETE FROM tournament_registrations WHERE team_id=?", (tid,))
    run("DELETE FROM messages WHERE team_id=?", (tid,))
    run("DELETE FROM team_members WHERE team_id=?", (tid,))
    run("DELETE FROM teams WHERE id=?", (tid,))


def leave_team(tid, sid):
    """Remove a student from a team. The leader role passes to the member who joined
    first, and a team left without students is deleted."""
    run("DELETE FROM team_members WHERE team_id=? AND student_id=?", (tid, sid))
    left = query("SELECT student_id FROM team_members WHERE team_id=? ORDER BY rowid", (tid,))
    if not left:
        delete_team(tid)
    elif query("SELECT 1 FROM teams WHERE id=? AND owner=?", (tid, sid)):
        run("UPDATE teams SET owner=? WHERE id=?", (left[0]["student_id"], tid))


def delete_activity(aid):
    for t in query("SELECT id FROM tournaments WHERE activity_id=?", (aid,)):
        run("DELETE FROM tournament_registrations WHERE tournament_id=?", (t["id"],))
    run("DELETE FROM tournaments WHERE activity_id=?", (aid,))
    for t in query("SELECT id FROM teams WHERE activity_id=?", (aid,)):
        delete_team(t["id"])
    run("DELETE FROM activities WHERE id=?", (aid,))


def activity_section(user, kind):
    """The Individual and Team lists. Team activities also open their teams."""
    is_admin = user["role"] == "admin"
    sid = user["student_id"]
    is_team = kind == "team"
    holder = ft.Container()

    def box(content, on_click=None):
        return ft.Container(content=content, bgcolor=FIELD, border_radius=10, padding=12,
                            on_click=on_click)

    # ------------------------------------------------------------ activity list
    def show_list(note="", ok=True, update=True, confirm_id=None):
        rows = query("SELECT * FROM activities WHERE kind=? ORDER BY date", (kind,))
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        controls = [ft.Text(f"{KIND_NAME[kind]} activities", size=18, weight=ft.FontWeight.BOLD), msg]

        def ask_delete(aid):
            if confirm_id == aid:
                delete_activity(aid)
                show_list(note="Activity deleted")
            else:
                show_list(confirm_id=aid)

        for a in rows:
            row = [ft.Column([ft.Text(a["title"], weight=ft.FontWeight.BOLD),
                              ft.Text(a["date"], size=12, color=MUTED),
                              ft.Text(a["description"] or "", size=13)],
                             spacing=2, expand=True)]
            if is_admin:
                if confirm_id == a["id"]:
                    row.append(ft.Button("Tap again to delete", bgcolor="red", color=WHITE,
                                         on_click=lambda e, aid=a["id"]: ask_delete(aid)))
                else:
                    row.append(ft.IconButton(icon=ft.Icons.DELETE, icon_color="red",
                                             tooltip="Delete activity",
                                             on_click=lambda e, aid=a["id"]: ask_delete(aid)))
            if is_team:
                row.append(ft.Icon(ft.Icons.CHEVRON_RIGHT))
            controls.append(box(ft.Row(row),
                                on_click=(lambda e, aid=a["id"]: show_teams(aid)) if is_team else None))
        if not rows:
            controls.append(ft.Text("No activities yet", color=MUTED))

        if is_admin:
            title_f = ft.TextField(label="Title")
            desc_f = ft.TextField(label="Description", multiline=True, min_lines=2)
            date_f = ft.TextField(label="Date (YYYY-MM-DD)", value=str(date.today()))

            def add(e):
                if not title_f.value.strip():
                    msg.value, msg.color = "Enter the title", "red"
                elif not valid_date(date_f.value):
                    msg.value, msg.color = "Date must look like 2026-12-31", "red"
                else:
                    run("INSERT INTO activities(title,description,tags,date,kind) VALUES (?,?,?,?,?)",
                        (title_f.value.strip(), (desc_f.value or "").strip(), "", date_f.value.strip(), kind))
                    show_list(note="Activity added")
                    return
                msg.update()

            controls += [ft.Divider(),
                         ft.Text(f"Add a {KIND_NAME[kind].lower()} activity", weight=ft.FontWeight.BOLD),
                         title_f, desc_f, date_f, action_button("Add activity", add)]
        holder.content = ft.Column(controls, spacing=10)
        if update:
            holder.update()

    # ------------------------------------------------------------ teams of one activity
    def show_teams(aid, note="", ok=True, confirm_team=None):
        act = query("SELECT * FROM activities WHERE id=?", (aid,))
        if not act:
            show_list()
            return
        act = act[0]
        teams = query("SELECT * FROM teams WHERE activity_id=? ORDER BY id", (aid,))
        members = query("""SELECT m.team_id, m.student_id, u.name FROM team_members m
                           LEFT JOIN users u ON u.student_id=m.student_id
                           WHERE m.team_id IN (SELECT id FROM teams WHERE activity_id=?)
                           ORDER BY m.rowid""", (aid,))
        by_team = {}
        for m in members:
            by_team.setdefault(m["team_id"], []).append(m)
        mine = next((t["id"] for t in teams
                     if any(m["student_id"] == sid for m in by_team.get(t["id"], []))), None)
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")

        def join(tid):
            if query("""SELECT 1 FROM team_members m JOIN teams t ON t.id=m.team_id
                        WHERE m.student_id=? AND t.activity_id=?""", (sid, aid)):
                show_teams(aid, note="You are already in a team for this activity", ok=False)
                return
            run("INSERT OR IGNORE INTO team_members(team_id,student_id) VALUES (?,?)", (tid, sid))
            show_teams(aid, note="You joined the team")

        def leave(tid):
            leave_team(tid, sid)
            show_teams(aid, note="You left the team")

        def make_leader(tid, new_leader):
            if not query("SELECT 1 FROM teams WHERE id=? AND owner=?", (tid, sid)):
                show_teams(aid, note="Only the team leader can do this", ok=False)
                return
            run("UPDATE teams SET owner=? WHERE id=?", (new_leader, tid))
            show_teams(aid, note="Leadership handed over")

        def remove_team(tid):
            if confirm_team == tid:
                delete_team(tid)
                show_teams(aid, note="Team deleted")
            else:
                show_teams(aid, confirm_team=tid)

        controls = [
            ft.Row([ft.IconButton(icon=ft.Icons.ARROW_BACK, on_click=lambda e: show_list()),
                    ft.Column([ft.Text(act["title"], size=18, weight=ft.FontWeight.BOLD),
                               ft.Text(act["date"], size=12, color=MUTED)],
                              spacing=2, expand=True)]),
            ft.Text(act["description"] or "", size=13), msg,
            ft.Text(f"Teams ({len(teams)})", weight=ft.FontWeight.BOLD)]

        for t in teams:
            ms = by_team.get(t["id"], [])
            lines = [ft.Text(t["name"], weight=ft.FontWeight.BOLD, size=16),
                     ft.Text(f"{len(ms)} student(s)", size=12, color=MUTED)]
            for m in ms:
                is_lead = m["student_id"] == t["owner"]
                label = (f"•  {m['name'] or m['student_id']}  ·  {m['student_id']}"
                         + ("  (you)" if m["student_id"] == sid else "")
                         + ("  ·  Leader" if is_lead else ""))
                row = [ft.Text(label, size=13, expand=True,
                               weight=ft.FontWeight.BOLD if is_lead else None)]
                if t["owner"] == sid and not is_lead and not is_admin:
                    row.append(ft.TextButton("Make leader",
                                             on_click=lambda e, tid=t["id"], n=m["student_id"]: make_leader(tid, n)))
                lines.append(ft.Row(row))
            buttons = []
            if is_admin:
                buttons.append(ft.Button("Tap again to delete" if confirm_team == t["id"] else "Delete team",
                                         bgcolor="red", color=WHITE,
                                         on_click=lambda e, tid=t["id"]: remove_team(tid)))
            elif mine == t["id"]:
                buttons.append(ft.Button("Leave team", bgcolor=FIELD, color=ACCENT,
                                         on_click=lambda e, tid=t["id"]: leave(tid)))
            elif mine is None:
                buttons.append(ft.Button("Join team", bgcolor=PURPLE, color=WHITE,
                                         on_click=lambda e, tid=t["id"]: join(tid)))
            controls.append(box(ft.Column(lines + [ft.Row(buttons, wrap=True)], spacing=3)))
        if not teams:
            controls.append(ft.Text("No teams yet" + ("" if is_admin else ". Create the first one!"),
                                    color=MUTED))

        if not is_admin:
            controls.append(ft.Divider())
            if mine is not None:
                controls.append(ft.Text("You are already in a team for this activity. "
                                        "Leave it first if you want to create another one.",
                                        size=13, color=MUTED))
            else:
                name_f = ft.TextField(label="Team name")

                def create(e):
                    n = name_f.value.strip()
                    if not n:
                        msg.value, msg.color = "Enter a name for your team", "red"
                        msg.update()
                    elif any(t["name"].lower() == n.lower() for t in teams):
                        msg.value, msg.color = "A team with this name already exists", "red"
                        msg.update()
                    else:
                        tid = run("INSERT INTO teams(name,activity_id,description,owner) VALUES (?,?,?,?)",
                                  (n, aid, "", sid))
                        run("INSERT OR IGNORE INTO team_members(team_id,student_id) VALUES (?,?)",
                            (tid, sid))
                        show_teams(aid, note=f"Team “{n}” created. You are its first member.")

                controls += [ft.Text("Create a team", weight=ft.FontWeight.BOLD),
                             name_f, action_button("Create team", create)]
        holder.content = ft.Column(controls, spacing=10)
        holder.update()

    show_list(update=False)
    return holder


def suggestions_view(user):
    """Students suggest activities; admins approve or reject them."""
    is_admin = user["role"] == "admin"
    sid = user["student_id"]
    holder = ft.Container()

    def box(content):
        return ft.Container(content=content, bgcolor=FIELD, border_radius=10, padding=12)

    def status_text(s):
        return ft.Text(s["status"].capitalize(), weight=ft.FontWeight.BOLD,
                       color=STATUS_COLOR.get(s["status"], MUTED))

    def show(note="", ok=True, update=True):
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        controls = [ft.Text("Suggestions", size=18, weight=ft.FontWeight.BOLD), msg]

        if is_admin:
            pending = query("""SELECT s.*, u.name FROM activity_suggestions s
                               LEFT JOIN users u ON u.student_id=s.student_id
                               WHERE s.status='pending' ORDER BY s.id""")
            controls.append(ft.Text(f"Waiting for your decision ({len(pending)})",
                                    weight=ft.FontWeight.BOLD))

            def approve(sug_id, date_f):
                row = query("SELECT * FROM activity_suggestions WHERE id=? AND status='pending'", (sug_id,))
                if not row:
                    show(note="This suggestion was already handled", ok=False)
                elif not valid_date(date_f.value):
                    msg.value, msg.color = "Pick a date like 2026-12-31 before approving", "red"
                    msg.update()
                else:
                    r = row[0]
                    run("INSERT INTO activities(title,description,tags,date,kind) VALUES (?,?,?,?,?)",
                        (r["title"], r["description"], "", date_f.value.strip(), r["kind"]))
                    run("UPDATE activity_suggestions SET status='approved', reason='' WHERE id=?", (sug_id,))
                    show(note=f"“{r['title']}” approved and added to {KIND_NAME[r['kind']]} activities")

            def reject(sug_id, reason_f):
                row = query("SELECT * FROM activity_suggestions WHERE id=? AND status='pending'", (sug_id,))
                if not row:
                    show(note="This suggestion was already handled", ok=False)
                else:
                    run("UPDATE activity_suggestions SET status='rejected', reason=? WHERE id=?",
                        ((reason_f.value or "").strip(), sug_id))
                    show(note=f"“{row[0]['title']}” rejected")

            for s in pending:
                date_f = ft.TextField(label="Activity date (YYYY-MM-DD)", value=str(date.today()))
                reason_f = ft.TextField(label="Reason for rejecting (optional)")
                controls.append(box(ft.Column([
                    ft.Text(s["title"], weight=ft.FontWeight.BOLD),
                    ft.Text(f"{KIND_NAME.get(s['kind'], s['kind'])}  ·  from {s['name'] or s['student_id']} "
                            f"({s['student_id']})  ·  {s['ts']}", size=12, color=MUTED),
                    ft.Text(s["description"] or "", size=13),
                    date_f,
                    ft.Button("Approve and add", bgcolor=GREEN, color=INK,
                              on_click=lambda e, i=s["id"], d=date_f: approve(i, d)),
                    reason_f,
                    ft.Button("Reject", bgcolor="red", color=WHITE,
                              on_click=lambda e, i=s["id"], r=reason_f: reject(i, r))],
                    spacing=8)))
            if not pending:
                controls.append(ft.Text("No suggestions waiting", color=MUTED))

            done = query("""SELECT s.*, u.name FROM activity_suggestions s
                            LEFT JOIN users u ON u.student_id=s.student_id
                            WHERE s.status!='pending' ORDER BY s.id DESC LIMIT 20""")
            if done:
                controls += [ft.Divider(), ft.Text("Already reviewed", weight=ft.FontWeight.BOLD)]
                for s in done:
                    lines = [ft.Row([ft.Text(s["title"], expand=True), status_text(s)]),
                             ft.Text(f"{KIND_NAME.get(s['kind'], s['kind'])}  ·  from "
                                     f"{s['name'] or s['student_id']}", size=12, color=MUTED)]
                    if s["reason"]:
                        lines.append(ft.Text(f"Reason: {s['reason']}", size=12, color=MUTED))
                    controls.append(box(ft.Column(lines, spacing=2)))
        else:
            title_f = ft.TextField(label="Activity name")
            desc_f = ft.TextField(label="Describe the activity", multiline=True, min_lines=2)
            kind_f = ft.Dropdown(label="Type", value="individual", options=[
                ft.DropdownOption(key="individual", text="Individual"),
                ft.DropdownOption(key="team", text="Team")])

            def send(e):
                if not title_f.value.strip():
                    msg.value, msg.color = "Enter the activity name", "red"
                    msg.update()
                    return
                run("""INSERT INTO activity_suggestions(student_id,title,description,kind,status,reason,ts)
                       VALUES (?,?,?,?,'pending','',?)""",
                    (sid, title_f.value.strip(), (desc_f.value or "").strip(), kind_f.value or "individual",
                     datetime.now().strftime("%Y-%m-%d %H:%M")))
                show(note="Suggestion sent. The instructors will review it.")

            controls += [ft.Text("Suggest an activity to the instructors", weight=ft.FontWeight.BOLD),
                         title_f, desc_f, kind_f, action_button("Send suggestion", send),
                         ft.Divider(), ft.Text("My suggestions", weight=ft.FontWeight.BOLD)]
            mine = query("SELECT * FROM activity_suggestions WHERE student_id=? ORDER BY id DESC", (sid,))
            for s in mine:
                lines = [ft.Row([ft.Text(s["title"], weight=ft.FontWeight.BOLD, expand=True),
                                 status_text(s)]),
                         ft.Text(f"{KIND_NAME.get(s['kind'], s['kind'])}  ·  {s['ts']}",
                                 size=12, color=MUTED)]
                if s["status"] == "rejected" and s["reason"]:
                    lines.append(ft.Text(f"Reason: {s['reason']}", size=13))
                controls.append(box(ft.Column(lines, spacing=2)))
            if not mine:
                controls.append(ft.Text("You have not suggested anything yet", color=MUTED))

        holder.content = ft.Column(controls, spacing=10)
        if update:
            holder.update()

    show(update=False)
    return holder


# ---------------------------------------------------------------- Tournaments
def tournament_status(t):
    today = str(date.today())
    if today < t["start_date"]:
        return "Upcoming"
    if today > t["end_date"]:
        return "Finished"
    return "Ongoing"


def registration_open(t):
    return tournament_status(t) != "Finished" and str(date.today()) <= t["reg_deadline"]


def status_color(s):
    return {"Upcoming": ACCENT, "Ongoing": GREEN}.get(s, MUTED)


TOUR_SQL = """SELECT t.*, a.title AS act_title, a.kind AS act_kind,
              (SELECT COUNT(*) FROM tournament_registrations r WHERE r.tournament_id=t.id) AS nreg
              FROM tournaments t LEFT JOIN activities a ON a.id=t.activity_id"""


def tournaments_view(user):
    is_admin = user["role"] == "admin"
    sid = user["student_id"]
    holder = ft.Container()

    def box(content, on_click=None):
        return ft.Container(content=content, bgcolor=FIELD, border_radius=10, padding=12,
                            on_click=on_click)

    def line(label, value):
        if not value:
            return None
        return ft.Column([ft.Text(label, size=12, color=MUTED), ft.Text(value)], spacing=0)

    def dates_text(t):
        return t["start_date"] if t["start_date"] == t["end_date"] else f"{t['start_date']}  to  {t['end_date']}"

    def count_text(t):
        return f"{t['nreg']} / {t['max_participants']}" if t["max_participants"] else f"{t['nreg']} registered"

    def my_team_for(act_id):
        r = query("""SELECT t.* FROM teams t JOIN team_members m ON m.team_id=t.id
                     WHERE t.activity_id=? AND m.student_id=?""", (act_id, sid))
        return r[0] if r else None

    # ------------------------------------------------------------ list
    def show_list(note="", ok=True, flt="all", update=True):
        rows = query(TOUR_SQL)
        for t in rows:
            t["status"] = tournament_status(t)
        shown = [t for t in rows if flt == "all" or (flt == "finished") == (t["status"] == "Finished")]
        live = sorted([t for t in shown if t["status"] != "Finished"], key=lambda t: t["start_date"])
        done = sorted([t for t in shown if t["status"] == "Finished"], key=lambda t: t["start_date"],
                      reverse=True)
        mine_ind = {r["tournament_id"] for r in query(
            "SELECT tournament_id FROM tournament_registrations WHERE student_id=? AND team_id=0", (sid,))}
        mine_team = {r["tournament_id"] for r in query(
            """SELECT tournament_id FROM tournament_registrations
               WHERE team_id IN (SELECT team_id FROM team_members WHERE student_id=?)""", (sid,))}
        mine = mine_ind | mine_team

        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        filters = ft.Row([
            ft.Button(label, on_click=lambda e, k=k: show_list(flt=k),
                      bgcolor=PURPLE if k == flt else FIELD, color=WHITE if k == flt else ACCENT)
            for k, label in (("all", "All"), ("upcoming", "Upcoming"), ("finished", "Finished"))],
            spacing=8, scroll=ft.ScrollMode.AUTO)
        controls = [ft.Text("Tournaments", size=18, weight=ft.FontWeight.BOLD), msg, filters]
        for t in live + done:
            tags = [ft.Text(t["status"], weight=ft.FontWeight.BOLD, color=status_color(t["status"]))]
            if not is_admin and t["id"] in mine:
                tags.append(ft.Text("Registered ✓", size=12, color=GREEN, weight=ft.FontWeight.BOLD))
            controls.append(box(ft.Row([
                ft.Column([
                    ft.Text(t["title"], weight=ft.FontWeight.BOLD),
                    ft.Text(f"{t['act_title'] or 'Activity removed'}  ·  "
                            f"{KIND_NAME.get(t['act_kind'], '')}", size=12, color=MUTED),
                    ft.Text(dates_text(t), size=12, color=MUTED),
                    ft.Text(count_text(t), size=12, color=MUTED)], spacing=2, expand=True),
                ft.Column(tags, spacing=2, horizontal_alignment=ft.CrossAxisAlignment.END),
                ft.Icon(ft.Icons.CHEVRON_RIGHT)]),
                on_click=lambda e, tid=t["id"]: show_detail(tid)))
        if not shown:
            controls.append(ft.Text("No tournaments here", color=MUTED))
        if is_admin:
            controls += [ft.Divider(), action_button("New tournament", lambda e: show_form())]
        holder.content = ft.Column(controls, spacing=10)
        if update:
            holder.update()

    # ------------------------------------------------------------ detail
    def show_detail(tid, note="", ok=True, confirm_delete=False):
        found = query(TOUR_SQL + " WHERE t.id=?", (tid,))
        if not found:
            show_list()
            return
        t = found[0]
        status = tournament_status(t)
        is_team = t["act_kind"] == "team"
        open_now = registration_open(t)
        full = bool(t["max_participants"]) and t["nreg"] >= t["max_participants"]
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")

        controls = [
            ft.Row([ft.IconButton(icon=ft.Icons.ARROW_BACK, on_click=lambda e: show_list()),
                    ft.Column([ft.Text(t["title"], size=18, weight=ft.FontWeight.BOLD),
                               ft.Text(status, weight=ft.FontWeight.BOLD, color=status_color(status))],
                              spacing=2, expand=True)]),
            msg]
        for label, value in (
                ("Activity", f"{t['act_title'] or 'Activity removed'} ({KIND_NAME.get(t['act_kind'], '')})"),
                ("Date", dates_text(t)), ("Time", t["time"]), ("Location", t["location"]),
                ("Registration deadline", t["reg_deadline"]), ("Prize", t["prize"]),
                ("About", t["description"]), ("Rules and format", t["rules"]),
                ("Registered", count_text(t) + (" teams" if is_team else " students"))):
            c = line(label, value)
            if c:
                controls.append(c)

        # ------------------------- registration actions
        def reg_exists_individual():
            return query("""SELECT 1 FROM tournament_registrations
                            WHERE tournament_id=? AND student_id=? AND team_id=0""", (tid, sid))

        def register_individual(e):
            fresh = query(TOUR_SQL + " WHERE t.id=?", (tid,))[0]
            if not registration_open(fresh):
                show_detail(tid, note="Registration is closed", ok=False)
            elif fresh["max_participants"] and fresh["nreg"] >= fresh["max_participants"]:
                show_detail(tid, note="This tournament is full", ok=False)
            elif reg_exists_individual():
                show_detail(tid, note="You are already registered")
            else:
                run("""INSERT INTO tournament_registrations(tournament_id,student_id,team_id,ts)
                       VALUES (?,?,0,?)""", (tid, sid, datetime.now().strftime("%Y-%m-%d %H:%M")))
                show_detail(tid, note="You are registered")

        def cancel_individual(e):
            if not registration_open(t):
                show_detail(tid, note="The registration deadline has passed", ok=False)
                return
            run("DELETE FROM tournament_registrations WHERE tournament_id=? AND student_id=? AND team_id=0",
                (tid, sid))
            show_detail(tid, note="Registration cancelled")

        def register_team(team_id):
            fresh = query(TOUR_SQL + " WHERE t.id=?", (tid,))[0]
            team = query("SELECT * FROM teams WHERE id=? AND owner=?", (team_id, sid))
            if not team:
                show_detail(tid, note="Only the team leader can register the team", ok=False)
            elif not registration_open(fresh):
                show_detail(tid, note="Registration is closed", ok=False)
            elif fresh["max_participants"] and fresh["nreg"] >= fresh["max_participants"]:
                show_detail(tid, note="This tournament is full", ok=False)
            elif query("SELECT 1 FROM tournament_registrations WHERE tournament_id=? AND team_id=?",
                       (tid, team_id)):
                show_detail(tid, note="Your team is already registered")
            else:
                run("""INSERT INTO tournament_registrations(tournament_id,student_id,team_id,ts)
                       VALUES (?,?,?,?)""", (tid, sid, team_id, datetime.now().strftime("%Y-%m-%d %H:%M")))
                show_detail(tid, note=f"Team “{team[0]['name']}” is registered")

        def cancel_team(team_id):
            if not query("SELECT 1 FROM teams WHERE id=? AND owner=?", (team_id, sid)):
                show_detail(tid, note="Only the team leader can cancel the registration", ok=False)
            elif not registration_open(t):
                show_detail(tid, note="The registration deadline has passed", ok=False)
            else:
                run("DELETE FROM tournament_registrations WHERE tournament_id=? AND team_id=?",
                    (tid, team_id))
                show_detail(tid, note="Team registration cancelled")

        if not is_admin:
            controls.append(ft.Divider())
            controls.append(ft.Text("Registration", weight=ft.FontWeight.BOLD))
            if not is_team:
                if reg_exists_individual():
                    controls.append(ft.Text("You are registered ✓", color=GREEN, weight=ft.FontWeight.BOLD))
                    if open_now:
                        controls.append(ft.Button("Cancel registration", on_click=cancel_individual,
                                                  bgcolor="red", color=WHITE))
                elif status == "Finished" or not open_now:
                    controls.append(ft.Text("Registration is closed", color=MUTED))
                elif full:
                    controls.append(ft.Button("Full", disabled=True))
                else:
                    controls.append(action_button("Register", register_individual))
            else:
                team = my_team_for(t["activity_id"])
                if not team:
                    controls.append(ft.Text(
                        f"To take part, create or join a team for “{t['act_title']}” first "
                        "(Activities, then Team).", size=13, color=MUTED))
                else:
                    leader = query("SELECT name FROM users WHERE student_id=?", (team["owner"],))
                    leader_name = (leader[0]["name"] if leader else None) or team["owner"]
                    is_leader = team["owner"] == sid
                    registered = query("SELECT 1 FROM tournament_registrations WHERE tournament_id=? AND team_id=?",
                                       (tid, team["id"]))
                    if registered:
                        controls.append(ft.Text(f"Your team “{team['name']}” is registered ✓",
                                                color=GREEN, weight=ft.FontWeight.BOLD))
                        if is_leader and open_now:
                            controls.append(ft.Button("Cancel team registration", bgcolor="red", color=WHITE,
                                                      on_click=lambda e, i=team["id"]: cancel_team(i)))
                        elif not is_leader:
                            controls.append(ft.Text(f"Only the team leader ({leader_name}) can change it.",
                                                    size=13, color=MUTED))
                    elif status == "Finished" or not open_now:
                        controls.append(ft.Text("Registration is closed", color=MUTED))
                    elif not is_leader:
                        controls.append(ft.Text(
                            f"Only your team leader ({leader_name}) can register “{team['name']}”.",
                            size=13, color=MUTED))
                    elif full:
                        controls.append(ft.Button("Full", disabled=True))
                    else:
                        controls.append(action_button(f"Register team “{team['name']}”",
                                                      lambda e, i=team["id"]: register_team(i)))

        # ------------------------- admin: who registered + edit/delete
        if is_admin:
            regs = query("""SELECT r.*, u.name, tm.name AS team_name, tm.owner
                            FROM tournament_registrations r
                            LEFT JOIN users u ON u.student_id=r.student_id
                            LEFT JOIN teams tm ON tm.id=r.team_id
                            WHERE r.tournament_id=? ORDER BY r.id""", (tid,))
            controls += [ft.Divider(), ft.Text(f"Registered ({len(regs)})", weight=ft.FontWeight.BOLD)]
            for r in regs:
                if r["team_id"]:
                    ms = query("""SELECT m.student_id, u.name FROM team_members m
                                  LEFT JOIN users u ON u.student_id=m.student_id
                                  WHERE m.team_id=? ORDER BY m.rowid""", (r["team_id"],))
                    lines = [ft.Text(r["team_name"] or "Team removed", weight=ft.FontWeight.BOLD)]
                    lines += [ft.Text(f"•  {m['name'] or m['student_id']}  ·  {m['student_id']}"
                                      + ("  ·  Leader" if m["student_id"] == r["owner"] else ""), size=13)
                              for m in ms]
                else:
                    lines = [ft.Text(f"{r['name'] or r['student_id']}  ·  {r['student_id']}"),
                             ft.Text(r["ts"], size=12, color=MUTED)]
                controls.append(box(ft.Column(lines, spacing=2)))
            if not regs:
                controls.append(ft.Text("Nobody has registered yet", color=MUTED))

            def delete_this(e):
                if not confirm_delete:
                    show_detail(tid, confirm_delete=True)
                    return
                run("DELETE FROM tournament_registrations WHERE tournament_id=?", (tid,))
                run("DELETE FROM tournaments WHERE id=?", (tid,))
                show_list(note="Tournament deleted")

            controls += [ft.Divider(),
                         ft.Button("Edit tournament", on_click=lambda e: show_form(tid),
                                   bgcolor=PURPLE, color=WHITE),
                         ft.Button("Tap again to delete this tournament" if confirm_delete
                                   else "Delete this tournament", on_click=delete_this,
                                   bgcolor="red", color=WHITE)]
        holder.content = ft.Column(controls, spacing=10)
        holder.update()

    # ------------------------------------------------------------ create / edit form (admin)
    def show_form(tid=None):
        editing = None
        if tid:
            r = query("SELECT * FROM tournaments WHERE id=?", (tid,))
            editing = r[0] if r else None
        has_regs = bool(editing and query(
            "SELECT 1 FROM tournament_registrations WHERE tournament_id=?", (editing["id"],)))
        acts = query("SELECT id, title, kind FROM activities ORDER BY title")
        msg = ft.Text("", size=13, color="red")
        g = lambda k, d="": editing[k] if editing else d
        title_f = ft.TextField(label="Tournament name", value=g("title"))
        act_f = ft.Dropdown(label="Activity", value=str(editing["activity_id"]) if editing else None,
                            disabled=has_regs,
                            options=[ft.DropdownOption(key=str(a["id"]),
                                                       text=f"{a['title']} ({KIND_NAME.get(a['kind'], '')})")
                                     for a in acts])
        start_f = ft.TextField(label="Start date (YYYY-MM-DD)", value=g("start_date", str(date.today())))
        end_f = ft.TextField(label="End date (YYYY-MM-DD)", value=g("end_date", str(date.today())))
        time_f = ft.TextField(label="Time (e.g. 10:00 to 14:00)", value=g("time"))
        loc_f = ft.TextField(label="Location", value=g("location"))
        desc_f = ft.TextField(label="About the tournament", multiline=True, min_lines=2, value=g("description"))
        rules_f = ft.TextField(label="Rules and format", multiline=True, min_lines=2, value=g("rules"))
        prize_f = ft.TextField(label="Prize", value=g("prize"))
        dead_f = ft.TextField(label="Registration deadline (YYYY-MM-DD)",
                              value=g("reg_deadline", str(date.today())))
        max_f = ft.TextField(label="Maximum participants (0 = no limit)",
                             value=str(g("max_participants", 0)))

        def save(e):
            def fail(text):
                msg.value = text
                msg.update()
            if not title_f.value.strip():
                return fail("Enter the tournament name")
            if not act_f.value:
                return fail("Choose the activity")
            if not (valid_date(start_f.value) and valid_date(end_f.value) and valid_date(dead_f.value)):
                return fail("Dates must look like 2026-12-31")
            if end_f.value.strip() < start_f.value.strip():
                return fail("The end date is before the start date")
            try:
                maxp = int((max_f.value or "0").strip())
                if maxp < 0:
                    raise ValueError
            except ValueError:
                return fail("Maximum participants must be 0 or a positive number")
            vals = (title_f.value.strip(), int(act_f.value), start_f.value.strip(), end_f.value.strip(),
                    (time_f.value or "").strip(), (loc_f.value or "").strip(), (desc_f.value or "").strip(),
                    (rules_f.value or "").strip(), (prize_f.value or "").strip(), dead_f.value.strip(), maxp)
            if editing:
                run("""UPDATE tournaments SET title=?, activity_id=?, start_date=?, end_date=?, time=?,
                       location=?, description=?, rules=?, prize=?, reg_deadline=?, max_participants=?
                       WHERE id=?""", vals + (editing["id"],))
                show_detail(editing["id"], note="Tournament updated")
            else:
                new_id = run("""INSERT INTO tournaments(title,activity_id,start_date,end_date,time,location,
                                description,rules,prize,reg_deadline,max_participants,created_by,ts)
                                VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                             vals + (sid, datetime.now().strftime("%Y-%m-%d %H:%M")))
                show_detail(new_id, note="Tournament created")

        controls = [
            ft.Row([ft.IconButton(icon=ft.Icons.ARROW_BACK,
                                  on_click=lambda e: show_detail(editing["id"]) if editing else show_list()),
                    ft.Text("Edit tournament" if editing else "New tournament", size=18,
                            weight=ft.FontWeight.BOLD, expand=True)]),
            title_f, act_f]
        if has_regs:
            controls.append(ft.Text("The activity can't be changed because people already registered.",
                                    size=12, color=MUTED))
        controls += [start_f, end_f, time_f, loc_f, desc_f, rules_f, prize_f, dead_f, max_f, msg,
                     action_button("Save tournament" if editing else "Create tournament", save)]
        holder.content = ft.Column(controls, spacing=10)
        holder.update()

    show_list(update=False)
    return holder


def activities_view(user):
    is_admin = user["role"] == "admin"
    content = ft.Container()
    tab_row = ft.Row(scroll=ft.ScrollMode.AUTO, spacing=8)
    builders = {"individual": lambda: activity_section(user, "individual"),
                "team": lambda: activity_section(user, "team"),
                "tournaments": lambda: tournaments_view(user),
                "suggestions": lambda: suggestions_view(user)}

    def labels():
        pending = ""
        if is_admin:
            n = len(query("SELECT 1 FROM activity_suggestions WHERE status='pending'"))
            pending = f" ({n})" if n else ""
        return [("individual", "Individual"), ("team", "Team"), ("tournaments", "Tournaments"),
                ("suggestions", "Suggestions" + pending)]

    def select(key, update=True):
        content.content = builders[key]()
        tab_row.controls = [
            ft.Button(label, on_click=lambda e, k=k: select(k),
                      bgcolor=PURPLE if k == key else FIELD,
                      color=WHITE if k == key else ACCENT)
            for k, label in labels()]
        if update:
            tab_row.update()
            content.update()

    select("individual", update=False)
    return ft.Column([ft.Text("Activities", size=26, weight=ft.FontWeight.BOLD), tab_row, content],
                     spacing=12)


# ======================================================================
#  CHATS PAGE (projects any student can create, shared tasks, a chat for each)
# ======================================================================
CHAT_POLL = {"id": 0}   # bumped whenever a chat is left, which stops its refresh loop


def stop_chat_poll():
    CHAT_POLL["id"] += 1


def chat_time(ts):
    """'2026-12-01 14:05' -> '14:05' for today, '12-01 14:05' for older messages."""
    ts = ts or ""
    if len(ts) <= 5:
        return ts
    return ts[11:] if ts.startswith(date.today().isoformat()) else ts[5:]


def now_text():
    return datetime.now().strftime("%Y-%m-%d %H:%M")


def delete_project(pid):
    run("DELETE FROM project_messages WHERE project_id=?", (pid,))
    for table in ("project_tasks", "project_invites", "project_members"):
        run(f"DELETE FROM {table} WHERE project_id=?", (pid,))
    run("DELETE FROM projects WHERE id=?", (pid,))


def leave_project(pid, sid):
    """Remove a student from a project. Their tasks become unassigned, the owner role passes
    to the member who joined first, and a project left without members is deleted."""
    run("DELETE FROM project_members WHERE project_id=? AND student_id=?", (pid, sid))
    run("UPDATE project_tasks SET assignee='' WHERE project_id=? AND assignee=?", (pid, sid))
    left = query("SELECT student_id FROM project_members WHERE project_id=? ORDER BY rowid", (pid,))
    if not left:
        delete_project(pid)
    elif query("SELECT 1 FROM projects WHERE id=? AND owner=?", (pid, sid)):
        run("UPDATE projects SET owner=? WHERE id=?", (left[0]["student_id"], pid))


def project_members(pid):
    return query("""SELECT m.student_id, u.name FROM project_members m
                    LEFT JOIN users u ON u.student_id=m.student_id
                    WHERE m.project_id=? ORDER BY m.rowid""", (pid,))


def chat_panel(user, page, pid, task_id=0):
    """Message list + input for one chat: the project chat (task_id=0) or a task's chat."""
    sid = user["student_id"]
    is_admin = user["role"] == "admin"
    owner = (query("SELECT owner FROM projects WHERE id=?", (pid,)) or [{"owner": ""}])[0]["owner"]
    stop_chat_poll()
    my_poll = CHAT_POLL["id"]
    cur = {"sig": None}
    photos = {}   # sender photos, loaded once per sender while this chat is open

    msgs = ft.ListView(expand=True, spacing=8, auto_scroll=True, padding=8)
    box = ft.TextField(hint_text="Write a message...", expand=True, on_submit=lambda e: send(e))

    def fetch():
        return query("""SELECT m.id, m.student_id, m.text, m.ts, u.name, u.role
                        FROM project_messages m LEFT JOIN users u ON u.student_id=m.student_id
                        WHERE m.project_id=? AND m.task_id=? ORDER BY m.id DESC LIMIT 100""",
                     (pid, task_id))[::-1]

    def load_photos(rows):
        new = {r["student_id"] for r in rows} - set(photos)
        if new:
            marks = ",".join("?" * len(new))
            found = {u["student_id"]: u["photo"] for u in query(
                f"SELECT student_id, photo FROM users WHERE student_id IN ({marks})", tuple(new))}
            for s in new:
                photos[s] = found.get(s, "")

    def delete_msg(mid):
        run("DELETE FROM project_messages WHERE id=?", (mid,))
        refresh()

    def bubble(r):
        mine = r["student_id"] == sid
        can_delete = mine or is_admin or owner == sid
        name = r["name"] or "Deleted user"
        if r.get("role") == "admin":
            name += " (Instructor)"
        sub = ft.Colors.with_opacity(0.8, WHITE) if mine else MUTED
        head = [ft.Text("You" if mine else name, size=12, weight=ft.FontWeight.BOLD,
                        color=WHITE if mine else ACCENT, expand=True),
                ft.Text(chat_time(r["ts"]), size=11, color=sub)]
        if can_delete:
            head.append(ft.Container(
                content=ft.Icon(ft.Icons.DELETE_OUTLINE, size=15, color=sub),
                on_click=lambda e, mid=r["id"]: delete_msg(mid), tooltip="Delete message"))
        inner = ft.Container(
            content=ft.Column([ft.Row(head, spacing=6),
                               ft.Text(r["text"], selectable=True, color=WHITE if mine else None)],
                              spacing=2),
            bgcolor=PURPLE if mine else FIELD, border_radius=12, padding=10, expand=True)
        if mine:
            return ft.Row([ft.Container(width=48), inner])
        return ft.Row([avatar(photos.get(r["student_id"]), 30), inner, ft.Container(width=40)],
                      vertical_alignment=ft.CrossAxisAlignment.START, spacing=6)

    def refresh(force=False, update=True):
        rows = fetch()
        sig = tuple(r["id"] for r in rows)
        if sig == cur["sig"] and not force:
            return
        cur["sig"] = sig
        load_photos(rows)
        msgs.controls = [bubble(r) for r in rows] or [
            ft.Text("No messages yet. Start the conversation!", color=MUTED)]
        if update:
            msgs.update()

    def send(e):
        text = (box.value or "").strip()[:1000]
        if not text:
            return
        run("INSERT INTO project_messages(project_id,task_id,student_id,text,ts) VALUES (?,?,?,?,?)",
            (pid, task_id, sid, text, now_text()))
        box.value = ""
        box.update()
        refresh()

    async def poll():
        """Checks for new messages every 2 seconds until this chat is left."""
        while CHAT_POLL["id"] == my_poll:
            await asyncio.sleep(2)
            if CHAT_POLL["id"] != my_poll:
                break
            try:
                await asyncio.to_thread(warm_cache, ["project_messages"])
                refresh()
            except Exception:
                break

    refresh(force=True, update=False)
    page.run_task(poll)
    return ft.Column([
        ft.Container(content=msgs, expand=True, border_radius=12,
                     bgcolor=ft.Colors.with_opacity(0.35, FIELD)),
        ft.Row([box, ft.IconButton(icon=ft.Icons.SEND, icon_color=WHITE,
                                   bgcolor=PURPLE, on_click=send)], spacing=8),
    ], spacing=10, expand=True)


def chats_view(user, page):
    sid = user["student_id"]
    is_admin = user["role"] == "admin"
    holder = ft.Container(expand=True)

    def box(content, on_click=None):
        return ft.Container(content=content, bgcolor=FIELD, border_radius=10, padding=12,
                            on_click=on_click)

    def back_row(title, on_back):
        return ft.Row([ft.IconButton(icon=ft.Icons.ARROW_BACK, on_click=lambda e: on_back()),
                       ft.Text(title, size=18, weight=ft.FontWeight.BOLD, expand=True)])

    def can_open(pid):
        if not query("SELECT 1 FROM projects WHERE id=?", (pid,)):
            return False
        return is_admin or bool(query(
            "SELECT 1 FROM project_members WHERE project_id=? AND student_id=?", (pid, sid)))

    # ------------------------------------------------------------ project list
    def show_list(note="", ok=True, update=True):
        stop_chat_poll()
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        controls = [ft.Text("Project Chats", size=26, weight=ft.FontWeight.BOLD), msg]

        def answer_invite(pid, accept):
            run("DELETE FROM project_invites WHERE project_id=? AND student_id=?", (pid, sid))
            if accept and query("SELECT 1 FROM projects WHERE id=?", (pid,)):
                run("INSERT OR IGNORE INTO project_members(project_id,student_id) VALUES (?,?)",
                    (pid, sid))
                show_project(pid)
            else:
                show_list(note="" if accept else "Invitation declined")

        if not is_admin:
            for inv in query("""SELECT i.project_id, i.invited_by, p.name, u.name AS by_name
                                FROM project_invites i JOIN projects p ON p.id=i.project_id
                                LEFT JOIN users u ON u.student_id=i.invited_by
                                WHERE i.student_id=?""", (sid,)):
                controls.append(box(ft.Column([
                    ft.Text(f"{inv['by_name'] or inv['invited_by']} invited you to "
                            f"“{inv['name']}”", weight=ft.FontWeight.BOLD),
                    ft.Row([ft.Button("Accept", bgcolor=GREEN, color=INK,
                                      on_click=lambda e, p=inv["project_id"]: answer_invite(p, True)),
                            ft.TextButton("Decline",
                                          on_click=lambda e, p=inv["project_id"]: answer_invite(p, False))],
                           spacing=8)], spacing=6)))

        sql = """SELECT p.id, p.name, p.description, p.owner,
                 (SELECT COUNT(*) FROM project_members m WHERE m.project_id=p.id) AS members,
                 (SELECT COUNT(*) FROM project_tasks t WHERE t.project_id=p.id AND t.done=0) AS open_tasks
                 FROM projects p"""
        if is_admin:
            rows = query(sql + " ORDER BY p.id DESC")
        else:
            rows = query(sql + " WHERE p.id IN (SELECT project_id FROM project_members "
                         "WHERE student_id=?) ORDER BY p.id DESC", (sid,))
        controls.append(ft.Text("All projects" if is_admin else "My projects",
                                weight=ft.FontWeight.BOLD, color=ACCENT, size=16))
        for p in rows:
            lines = [ft.Text(p["name"], weight=ft.FontWeight.BOLD),
                     ft.Text(f"{p['members']} members  ·  {p['open_tasks']} open tasks",
                             size=12, color=MUTED)]
            if p["description"]:
                lines.insert(1, ft.Text(p["description"], size=13))
            controls.append(box(
                ft.Row([ft.Column(lines, spacing=2, expand=True), ft.Icon(ft.Icons.CHEVRON_RIGHT)]),
                on_click=lambda e, pid=p["id"]: show_project(pid)))
        if not rows:
            controls.append(ft.Text("No projects yet" + ("" if is_admin else
                                    ". Create one below or wait for an invitation."), color=MUTED))

        if not is_admin:
            name_f = ft.TextField(label="Project name")
            desc_f = ft.TextField(label="Description (optional)", multiline=True,
                                  min_lines=2, max_lines=4)

            def create(e):
                n = name_f.value.strip()
                if not n:
                    msg.value, msg.color = "Enter a project name", "red"
                    msg.update()
                    return
                pid = run("INSERT INTO projects(name,description,owner,ts) VALUES (?,?,?,?)",
                          (n, (desc_f.value or "").strip(), sid, now_text()))
                run("INSERT INTO project_members(project_id,student_id) VALUES (?,?)", (pid, sid))
                show_project(pid)

            controls += [ft.Divider(), ft.Text("Create a project", weight=ft.FontWeight.BOLD),
                         name_f, desc_f, action_button("Create project", create)]

        holder.content = ft.Column(controls, spacing=10, expand=True, scroll=ft.ScrollMode.AUTO)
        if update:
            holder.update()

    # ------------------------------------------------------------ one project
    def show_project(pid, tab="chat", note="", ok=True, confirm=None):
        if not can_open(pid):
            show_list(note="This project is no longer available.", ok=False)
            return
        stop_chat_poll()
        p = query("SELECT * FROM projects WHERE id=?", (pid,))[0]
        msg = ft.Text(note, size=13, color=GREEN if ok else "red")
        tabs = ft.Row([ft.Button(label, on_click=lambda e, k=k: show_project(pid, k),
                                 bgcolor=PURPLE if k == tab else FIELD,
                                 color=WHITE if k == tab else ACCENT)
                       for k, label in (("chat", "Chat"), ("tasks", "Tasks"), ("members", "Members"))],
                      scroll=ft.ScrollMode.AUTO, spacing=8)
        if tab == "chat":
            content = chat_panel(user, page, pid, 0)
        elif tab == "tasks":
            content = tasks_tab(p, msg)
        else:
            content = members_tab(p, msg, confirm)
        holder.content = ft.Column([back_row(p["name"], show_list), tabs, msg, content],
                                   spacing=10, expand=True)
        holder.update()

    # ------------------------------------------------------------ tasks tab
    def tasks_tab(p, msg):
        pid = p["id"]
        members = project_members(pid)
        names = {m["student_id"]: m["name"] or m["student_id"] for m in members}
        controls = []

        if not is_admin:
            title_f = ft.TextField(label="New task")
            who_f = ft.Dropdown(
                label="Assign to", value="none",
                options=[ft.DropdownOption(key="none", text="Unassigned")]
                        + [ft.DropdownOption(key=s, text=n) for s, n in names.items()])
            due_f = ft.TextField(label="Due date (YYYY-MM-DD, optional)")

            def add_task(e):
                t = title_f.value.strip()
                d = due_f.value.strip()
                if not t:
                    msg.value, msg.color = "Enter a task title", "red"
                elif d and not valid_date(d):
                    msg.value, msg.color = "Use a date like 2026-12-31", "red"
                elif d and d < str(date.today()):
                    msg.value, msg.color = "The due date is already in the past", "red"
                else:
                    who = who_f.value if who_f.value in names else ""
                    run("""INSERT INTO project_tasks(project_id,title,assignee,due,created_by,ts)
                           VALUES (?,?,?,?,?,?)""", (pid, t, who, d, sid, now_text()))
                    show_project(pid, "tasks", note="Task added")
                    return
                msg.update()

            controls += [title_f, who_f, due_f, action_button("Add task", add_task), ft.Divider()]

        def toggle(tid):
            run("UPDATE project_tasks SET done=1-done WHERE id=?", (tid,))
            show_project(pid, "tasks")

        def remove(tid):
            run("DELETE FROM project_messages WHERE task_id=?", (tid,))
            run("DELETE FROM project_tasks WHERE id=?", (tid,))
            show_project(pid, "tasks", note="Task deleted")

        rows = query("""SELECT t.*,
                        (SELECT COUNT(*) FROM project_messages m WHERE m.task_id=t.id) AS msgs
                        FROM project_tasks t WHERE t.project_id=?
                        ORDER BY t.done, CASE WHEN t.due='' THEN 1 ELSE 0 END, t.due, t.id""", (pid,))
        today = str(date.today())
        for t in rows:
            done = bool(t["done"])
            overdue = (not done) and t["due"] and t["due"] < today
            title_kw = {}
            if done:
                title_kw = dict(color=ft.Colors.GREY,
                                style=ft.TextStyle(decoration=ft.TextDecoration.LINE_THROUGH))
            who = names.get(t["assignee"], t["assignee"]) if t["assignee"] else "Unassigned"
            info = who + (f"  ·  due {t['due']}" if t["due"] else "")
            buttons = [ft.Button(f"Chat ({t['msgs']})", bgcolor=PURPLE, color=WHITE,
                                 on_click=lambda e, tid=t["id"]: show_task_chat(pid, tid))]
            if not is_admin:
                buttons.append(ft.TextButton("Reopen" if done else "Done",
                                             on_click=lambda e, tid=t["id"]: toggle(tid)))
            if is_admin or p["owner"] == sid or t["created_by"] == sid:
                buttons.append(ft.TextButton("Delete", on_click=lambda e, tid=t["id"]: remove(tid)))
            controls.append(ft.Container(
                content=ft.Column([
                    ft.Text(t["title"], weight=ft.FontWeight.BOLD, **title_kw),
                    ft.Text(info, size=12, color="red" if overdue else MUTED,
                            weight=ft.FontWeight.BOLD if overdue else None),
                    ft.Row(buttons, wrap=True, spacing=6)], spacing=4),
                bgcolor=OVERDUE_BG if overdue else FIELD, border_radius=10, padding=12))
        if not rows:
            controls.append(ft.Text("No tasks yet", color=MUTED))
        return ft.Column(controls, spacing=10, expand=True, scroll=ft.ScrollMode.AUTO)

    def show_task_chat(pid, tid):
        if not can_open(pid):
            show_list(note="This project is no longer available.", ok=False)
            return
        t = query("SELECT * FROM project_tasks WHERE id=? AND project_id=?", (tid, pid))
        if not t:
            show_project(pid, "tasks", note="This task no longer exists.", ok=False)
            return
        t = t[0]
        stop_chat_poll()
        names = {m["student_id"]: m["name"] or m["student_id"] for m in project_members(pid)}
        who = names.get(t["assignee"], t["assignee"]) if t["assignee"] else "Unassigned"
        info = ("Done" if t["done"] else "Open") + f"  ·  {who}" + (f"  ·  due {t['due']}" if t["due"] else "")
        holder.content = ft.Column([
            back_row(t["title"], lambda: show_project(pid, "tasks")),
            ft.Text(info, size=13, color=MUTED),
            chat_panel(user, page, pid, tid)], spacing=10, expand=True)
        holder.update()

    # ------------------------------------------------------------ members tab
    def members_tab(p, msg, confirm):
        pid = p["id"]
        members = project_members(pid)
        controls = []
        if p["description"]:
            controls.append(ft.Text(p["description"], size=13, color=MUTED))
        controls.append(ft.Text(f"Members ({len(members)})", weight=ft.FontWeight.BOLD))

        def remove_member(s):
            leave_project(pid, s)
            show_project(pid, "members", note="Member removed")

        for m in members:
            is_owner = m["student_id"] == p["owner"]
            label = (f"{m['name'] or m['student_id']}  ·  {m['student_id']}"
                     + ("  (you)" if m["student_id"] == sid else "")
                     + ("  ·  Owner" if is_owner else ""))
            row = [ft.Text(label, size=13, expand=True,
                           weight=ft.FontWeight.BOLD if is_owner else None)]
            if p["owner"] == sid and not is_owner and not is_admin:
                row.append(ft.TextButton("Remove", on_click=lambda e, s=m["student_id"]: remove_member(s)))
            controls.append(ft.Row(row))

        pending = query("""SELECT i.student_id, u.name FROM project_invites i
                           LEFT JOIN users u ON u.student_id=i.student_id
                           WHERE i.project_id=?""", (pid,))
        if pending:
            controls.append(ft.Text("Pending invitations", weight=ft.FontWeight.BOLD))
            for i in pending:
                controls.append(ft.Text(f"•  {i['name'] or i['student_id']}  ·  {i['student_id']}",
                                        size=13, color=MUTED))

        if not is_admin:
            id_f = ft.TextField(label="Student ID to invite")

            def invite(e):
                s = id_f.value.strip()
                u = query("SELECT student_id, name FROM users WHERE student_id=? AND role='student'", (s,))
                if not s:
                    msg.value, msg.color = "Enter a student ID", "red"
                elif not u:
                    msg.value, msg.color = "No student with this ID", "red"
                elif any(m["student_id"] == s for m in members):
                    msg.value, msg.color = "This student is already in the project", "red"
                elif query("SELECT 1 FROM project_invites WHERE project_id=? AND student_id=?", (pid, s)):
                    msg.value, msg.color = "This student was already invited", "red"
                else:
                    run("INSERT INTO project_invites(project_id,student_id,invited_by,ts) VALUES (?,?,?,?)",
                        (pid, s, sid, now_text()))
                    show_project(pid, "members", note=f"Invitation sent to {u[0]['name'] or s}")
                    return
                msg.update()

            def leave(e):
                if confirm != "leave":
                    show_project(pid, "members", confirm="leave")
                    return
                leave_project(pid, sid)
                show_list(note="You left the project")

            controls += [ft.Divider(), ft.Text("Invite a student", weight=ft.FontWeight.BOLD),
                         id_f, action_button("Send invitation", invite), ft.Divider(),
                         ft.Button("Tap again to leave" if confirm == "leave" else "Leave project",
                                   bgcolor=FIELD, color=ACCENT, on_click=leave)]

        if is_admin or p["owner"] == sid:
            def delete(e):
                if confirm != "delete":
                    show_project(pid, "members", confirm="delete")
                    return
                delete_project(pid)
                show_list(note="Project deleted")

            controls.append(ft.Button("Tap again to delete" if confirm == "delete" else "Delete project",
                                      bgcolor="red", color=WHITE, on_click=delete))
        return ft.Column(controls, spacing=8, expand=True, scroll=ft.ScrollMode.AUTO)

    show_list(update=False)
    return holder


# ======================================================================
#  MAIN APP
# ======================================================================
PAGES = [
    ("Academic", ft.Icons.SCHOOL),
    ("Tools", ft.Icons.BUILD),
    ("Activities", ft.Icons.GROUPS),
    ("Chats", ft.Icons.CHAT),
]

# faint university-themed icons scattered around the screen edges
BG_ICONS = [
    (ft.Icons.SCHOOL, 70, dict(left=14, top=24)),
    (ft.Icons.MENU_BOOK, 56, dict(right=20, top=80)),
    (ft.Icons.EDIT, 48, dict(left=8, top=230)),
    (ft.Icons.ACCOUNT_BALANCE, 76, dict(right=6, bottom=170)),
    (ft.Icons.SCIENCE, 54, dict(left=26, bottom=90)),
    (ft.Icons.LIBRARY_BOOKS, 60, dict(right=70, bottom=16)),
    (ft.Icons.LIGHTBULB, 44, dict(left=150, bottom=18)),
]


def main(page: ft.Page):
    page.title = "UP Skill"
    page.padding = 0
    page.theme_mode = ft.ThemeMode.LIGHT
    def show_snack(text):
        try:
            page.show_dialog(ft.SnackBar(ft.Text(text), duration=5000))
        except Exception:
            try:
                page.snack_bar = ft.SnackBar(ft.Text(text))
                page.snack_bar.open = True
                page.update()
            except Exception:
                pass

    ERROR_HOOK["fn"] = show_snack
    init_db()
    state = {"user": None}

    # ------------------------------------------------------------ helpers
    def background():
        faint = ft.Colors.with_opacity(0.13, WHITE)
        return [ft.Container(content=ft.Icon(icon, size=size, color=faint), **pos)
                for icon, size, pos in BG_ICONS]

    def logo():
        return ft.Row(
            [ft.Text("UP", size=32, weight=ft.FontWeight.BOLD, color=WHITE),
             ft.Text("Skill", size=32, weight=ft.FontWeight.BOLD, color=MINT)],
            alignment=ft.MainAxisAlignment.CENTER, spacing=8,
        )

    def field(label, **kw):
        return ft.TextField(
            label=label, width=300, filled=True, bgcolor=FIELD, border_radius=10,
            border_color=ft.Colors.TRANSPARENT, focused_border_color=PURPLE, **kw)

    def main_button(text, on_click):
        return ft.Button(text, on_click=on_click, width=300, height=44,
                         bgcolor=GREEN, color=INK)

    def link_button(text, on_click):
        return ft.TextButton(text, on_click=on_click, style=ft.ButtonStyle(color=PURPLE))

    def auth_screen(controls):
        page.clean()
        page.appbar = None
        page.navigation_bar = None
        apply_palette(False)
        page.theme_mode = ft.ThemeMode.LIGHT
        page.bgcolor = PURPLE

        header = ft.Column(
            [ft.Container(
                content=ft.Icon(ft.Icons.SCHOOL, size=34, color=WHITE),
                bgcolor=ft.Colors.with_opacity(0.18, WHITE),
                width=64, height=64, border_radius=32, alignment=ft.Alignment(0, 0)),
             logo(),
             ft.Text("Your university, in your pocket", color=MINT, size=13)],
            horizontal_alignment=ft.CrossAxisAlignment.CENTER, spacing=6,
        )
        card = ft.Container(
            bgcolor=WHITE, border_radius=16, padding=20, width=340,
            content=ft.Column(controls, spacing=12, tight=True,
                              horizontal_alignment=ft.CrossAxisAlignment.CENTER),
        )
        body = ft.Container(
            left=0, right=0, top=0, bottom=0,
            content=ft.Column(
                [header, card], spacing=18, scroll=ft.ScrollMode.AUTO,
                alignment=ft.MainAxisAlignment.CENTER,
                horizontal_alignment=ft.CrossAxisAlignment.CENTER),
        )
        page.add(ft.Stack(background() + [body], expand=True))

    # ------------------------------------------------------------ login
    def role_switch(current, go):
        def btn(label, role):
            sel = current == role
            return ft.Button(label, on_click=lambda e: go(role), width=145,
                             bgcolor=PURPLE if sel else FIELD, color=WHITE if sel else PURPLE)
        return ft.Row([btn("Student", "student"), btn("Admin", "admin")],
                      spacing=10, alignment=ft.MainAxisAlignment.CENTER)

    def show_login(role="student"):
        sid = field("Admin ID" if role == "admin" else "Student ID")
        pw = field("Password", password=True, can_reveal_password=True)
        msg = ft.Text("", color="red", size=13)

        def do_login(e):
            try:
                state["user"] = auth_login(sid.value.strip(), pw.value, role)
            except CloudError as ex:
                msg.value = str(ex)
                msg.update()
                return
            show_home()

        auth_screen([role_switch(role, show_login), sid, pw, msg,
                     main_button("Login", do_login),
                     link_button("No account? Register", lambda e: show_register(role=role))])

    # ------------------------------------------------------------ register
    def show_register(note="", role="student"):
        is_admin = role == "admin"
        sid = field("Admin ID" if is_admin else "Student ID")
        name = field("Full name")
        pw = field("Password", password=True, can_reveal_password=True)
        group = ft.Dropdown(label="Your group", width=300,
                            options=[ft.DropdownOption(g) for g in GROUPS])
        code = field("Admin access code", password=True, can_reveal_password=True)
        msg = ft.Text(note, color=GREEN if note else "red", size=13)

        def do_register(e):
            if is_admin:
                filled = sid.value.strip() and name.value.strip() and pw.value and code.value.strip()
            else:
                filled = sid.value.strip() and name.value.strip() and pw.value and group.value
            if not filled:
                msg.value = "Please fill all fields"
            else:
                try:
                    state["user"] = auth_register(sid.value.strip(), name.value.strip(), pw.value,
                                                  role, group.value or "", code.value)
                except CloudError as ex:
                    msg.value = str(ex)
                else:
                    show_home()
                    return
            msg.color = "red"
            msg.update()

        fields = [sid, name, pw] + ([code] if is_admin else [group])
        auth_screen([role_switch(role, lambda r: show_register(role=r))] + fields + [
                     msg, main_button("Create account", do_register),
                     link_button("Back to login", lambda e: show_login(role))])

    # ------------------------------------------------------------ home
    def show_home(open_profile=False):
        page.clean()
        user = state["user"]
        mirror_users()
        dark = user.get("theme") == "dark"
        apply_palette(dark)
        page.theme_mode = ft.ThemeMode.DARK if dark else ft.ThemeMode.LIGHT
        page.bgcolor = ft.Colors.SURFACE
        body = ft.Container(padding=20, expand=True)
        is_admin = user["role"] == "admin"

        def show_page(i):
            stop_chat_poll()
            title = PAGES[i][0]
            if title == "Tools":
                body.content = ft.Column([tools_view(user)],
                                         scroll=ft.ScrollMode.AUTO, expand=True)
            elif title == "Academic":
                body.content = ft.Column([academic_view(user, page)],
                                         scroll=ft.ScrollMode.AUTO, expand=True)
            elif title == "Activities":
                body.content = ft.Column([activities_view(user)],
                                         scroll=ft.ScrollMode.AUTO, expand=True)
            else:
                body.content = ft.Column([chats_view(user, page)], expand=True)

        def on_nav(e):
            show_page(e.control.selected_index)
            body.update()

        def logout(e):
            stop_chat_poll()
            state["user"] = None
            show_login()

        def build_appbar():
            actions = []
            if is_admin:
                actions.append(ft.IconButton(icon=ft.Icons.ACCOUNT_CIRCLE, icon_color=WHITE,
                                             tooltip="My profile",
                                             on_click=lambda e: show_admin_profile()))
            else:
                actions.append(ft.Container(
                    content=avatar(user.get("photo"), 34),
                    on_click=lambda e: show_profile(),
                    padding=ft.Padding.symmetric(horizontal=6)))
            actions.append(ft.IconButton(icon=ft.Icons.LOGOUT, icon_color=WHITE, on_click=logout))
            page.appbar = ft.AppBar(title=ft.Text("UP Skill", color=WHITE),
                                    bgcolor=PURPLE, actions=actions)

        # ------------------------------------------------------ profile
        def show_profile(update=True, note="", ok=True):
            stop_chat_poll()
            sid = user["student_id"]
            used = delete_used(sid)
            msg = ft.Text(note, size=13, color=GREEN if ok else "red")

            def say(text, good=True):
                msg.value = text
                msg.color = GREEN if good else "red"
                msg.update()

            # photo
            async def pick_photo(e):
                try:
                    files = await get_picker(page).pick_files(
                        allow_multiple=False, file_type=ft.FilePickerFileType.IMAGE)
                    if not files:
                        return
                    f = files[0]
                    data = None
                    if getattr(f, "path", None):
                        with open(f.path, "rb") as fh:
                            data = fh.read()
                    elif getattr(f, "bytes", None):
                        data = f.bytes
                    if not data:
                        say("Could not read this photo, try another one", False)
                        return
                    if len(data) > 1_500_000:
                        say("Photo is too large (max 1.5 MB)", False)
                        return
                    photo_set(user, data, getattr(f, "name", "") or "photo.jpg")
                    build_appbar()
                    show_profile(note="Photo saved")
                except Exception as ex:
                    say(str(ex) if isinstance(ex, CloudError) else f"Could not open the gallery: {ex}", False)

            def remove_photo(e):
                try:
                    photo_remove(user)
                except CloudError as ex:
                    say(str(ex), False)
                    return
                build_appbar()
                show_profile(note="Photo removed")

            # name
            name_f = ft.TextField(label="Full name", value=user["name"])

            def save_name(e):
                n = name_f.value.strip()
                if not n:
                    say("Name can't be empty", False)
                    return
                try:
                    user_update(user, name=n)
                except CloudError as ex:
                    say(str(ex), False)
                    return
                show_profile(note="Name saved")

            # group
            group_f = ft.Dropdown(label="Group", value=user.get("grp") or None,
                                  options=[ft.DropdownOption(g) for g in GROUPS])

            def save_group(e):
                if not group_f.value:
                    say("Choose Group A or B", False)
                    return
                try:
                    user_update(user, grp=group_f.value)
                except CloudError as ex:
                    say(str(ex), False)
                    return
                show_profile(note=f"You are now in Group {group_f.value}")

            # theme
            def toggle_theme(e):
                new_theme = "dark" if e.control.value else "light"
                try:
                    user_update(user, theme=new_theme)
                except CloudError:
                    user["theme"] = new_theme      # server unreachable: keep it for this session
                show_home(open_profile=True)

            # delete profile
            pw_f = ft.TextField(label="Type your password to confirm", password=True,
                                can_reveal_password=True, disabled=used)

            def delete_profile(e):
                if used:
                    return
                try:
                    account_delete(sid, pw_f.value)
                except CloudError as ex:
                    say(str(ex), False)
                    return
                for tm in query("SELECT team_id FROM team_members WHERE student_id=?", (sid,)):
                    leave_team(tm["team_id"], sid)
                for pm in query("SELECT project_id FROM project_members WHERE student_id=?", (sid,)):
                    leave_project(pm["project_id"], sid)
                run("DELETE FROM project_invites WHERE student_id=? OR invited_by=?", (sid, sid))
                run("DELETE FROM project_messages WHERE student_id=?", (sid,))
                run("DELETE FROM tournament_registrations WHERE student_id=? AND team_id=0", (sid,))
                for table in ("tasks", "attendance", "team_members", "messages", "quiz_attempts",
                              "activity_suggestions"):
                    run(f"DELETE FROM {table} WHERE student_id=?", (sid,))
                # teams left without students are removed
                run("DELETE FROM teams WHERE id NOT IN (SELECT team_id FROM team_members)")
                run("DELETE FROM messages WHERE team_id NOT IN (SELECT id FROM teams)")
                run("DELETE FROM users WHERE student_id=?", (sid,))
                run("INSERT OR IGNORE INTO deleted_ids(student_id, ts) VALUES (?,?)",
                    (sid, datetime.now().strftime("%Y-%m-%d %H:%M")))
                state["user"] = None
                show_register(note="Profile deleted. You can register again with the same ID.")

            photo_buttons = [ft.Button("Change photo", on_click=pick_photo,
                                       bgcolor=PURPLE, color=WHITE)]
            if user.get("photo"):
                photo_buttons.append(ft.TextButton("Remove photo", on_click=remove_photo))

            body.content = ft.Column([
                ft.Text("Profile", size=26, weight=ft.FontWeight.BOLD),
                ft.Row([avatar(user.get("photo"), 72),
                        ft.Column([ft.Text(user["name"], size=18, weight=ft.FontWeight.BOLD),
                                   ft.Text(f"ID: {sid}", size=13, color=MUTED)], spacing=2)],
                       spacing=14),
                ft.Row(photo_buttons, spacing=8, wrap=True),
                msg,
                ft.Divider(),
                name_f, action_button("Save name", save_name),
                group_f, action_button("Save group", save_group),
                ft.Divider(),
                ft.Switch(label="Dark mode", value=dark, on_change=toggle_theme),
                ft.Divider(),
                ft.Text("Delete my profile", weight=ft.FontWeight.BOLD, color="red"),
                ft.Text("This deletes your account, tasks, attendance, teams and messages. "
                        "You can register again with the same ID, but you can only do this once.",
                        size=13, color=MUTED),
                ft.Text("You already used the one-time delete for this ID." if used else "",
                        size=13, color="red"),
                pw_f,
                ft.Button("Delete my profile", on_click=delete_profile,
                          bgcolor="red", color=WHITE, disabled=used),
            ], spacing=10, scroll=ft.ScrollMode.AUTO, expand=True)
            if update:
                body.update()
                page.update()

        # ------------------------------------------------------ admin profile
        def show_admin_profile(update=True, note="", ok=True):
            stop_chat_poll()
            sid = user["student_id"]
            msg = ft.Text(note, size=13, color=GREEN if ok else "red")

            def say(text, good=True):
                msg.value = text
                msg.color = GREEN if good else "red"
                msg.update()

            name_f = ft.TextField(label="Full name", value=user["name"])

            def save_name(e):
                n = name_f.value.strip()
                if not n:
                    say("Name can't be empty", False)
                    return
                try:
                    user_update(user, name=n)
                except CloudError as ex:
                    say(str(ex), False)
                    return
                show_admin_profile(note="Name saved")

            cur_f = ft.TextField(label="Current password", password=True, can_reveal_password=True)
            new_f = ft.TextField(label="New password", password=True, can_reveal_password=True)
            conf_f = ft.TextField(label="Repeat new password", password=True, can_reveal_password=True)

            def save_password(e):
                if not new_f.value:
                    say("Enter a new password", False)
                elif new_f.value != conf_f.value:
                    say("The new passwords do not match", False)
                else:
                    try:
                        password_change(sid, cur_f.value, new_f.value)
                    except CloudError as ex:
                        say(str(ex), False)
                    else:
                        show_admin_profile(note="Password changed")

            cloud_test = ft.Text("", size=13)

            def test_cloud(e):
                cloud_test.value = "Testing..."
                cloud_test.color = MUTED
                cloud_test.update()
                res = cloud_check()
                cloud_test.value = "\n".join(f"{'OK' if ok else 'FAILED'}  {what}: {detail}"
                                             for what, ok, detail in res)
                cloud_test.color = GREEN if all(ok for _, ok, _ in res) else "red"
                cloud_test.update()

            def toggle_theme(e):
                new_theme = "dark" if e.control.value else "light"
                try:
                    user_update(user, theme=new_theme)
                except CloudError:
                    user["theme"] = new_theme      # server unreachable: keep it for this session
                show_home(open_profile=True)

            body.content = ft.Column([
                ft.Text("Admin profile", size=26, weight=ft.FontWeight.BOLD),
                ft.Row([avatar("", 72),
                        ft.Column([ft.Text(user["name"], size=18, weight=ft.FontWeight.BOLD),
                                   ft.Text(f"Admin ID: {sid}", size=13, color=MUTED)], spacing=2)],
                       spacing=14),
                msg,
                ft.Divider(),
                name_f, action_button("Save name", save_name),
                ft.Divider(),
                ft.Text("Change password", weight=ft.FontWeight.BOLD),
                cur_f, new_f, conf_f, action_button("Change password", save_password),
                ft.Divider(),
                ft.Switch(label="Dark mode", value=dark, on_change=toggle_theme),
                ft.Divider(),
                ft.Text("Online server", weight=ft.FontWeight.BOLD),
                ft.Text("Connected to Supabase" if cloud_on() else
                        "Not set up: the app works on this phone only. Paste SUPABASE_URL and "
                        "SUPABASE_KEY at the top of main.py.", size=13, color=MUTED),
                cloud_test,
                ft.Button("Test connection", on_click=test_cloud, bgcolor=PURPLE, color=WHITE),
            ], spacing=10, scroll=ft.ScrollMode.AUTO, expand=True)
            if update:
                body.update()
                page.update()

        build_appbar()
        page.navigation_bar = ft.NavigationBar(
            destinations=[ft.NavigationBarDestination(icon=icon, label=label)
                          for label, icon in PAGES],
            on_change=on_nav,
        )
        if open_profile:
            (show_admin_profile if is_admin else show_profile)(update=False)
        else:
            show_page(0)
        page.add(body)

    show_login()


ft.run(main)
