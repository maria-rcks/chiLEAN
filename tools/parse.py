#!/usr/bin/env python3
"""Parse all 78 official BCN LeyChile snapshots (1980-2026) into a unified, byte-exact history.

Key steps:
1. Cleanly parse BCN get_norma_json HTML, stripping inline <span class="n"> marginal notes
   with "" (fixing 139 mid-word splices) while preserving marginal citations and footnotes.
2. Map the exact 1-to-1 Decreto 100 consolidation bijection between DL 3.464 (idNorma=7129
   at 2005-08-26: 129 alive permanent + 20 alive transitory) and Decreto 100 (idNorma=242302
   at 2005-09-22: 129 permanent + 20 transitory), preserving all 32 Pre2005 derogated
   provisions as well as Art. 112 (derogated in 2017).
3. Filter out pure BCN digitization/typesetting noise snapshots (where normalized core words
   did not change, e.g. 2003-01-06 or newline reflows) and project each surviving word's
   official 2026-04-16 typography backwards onto earlier versions (matching Leanvidhan's
   canon projection), leaving today's text 100% byte-for-byte identical to BCN 2026-04-16.
4. Compute minimal UTF-8 byte-offset splice/create/omit edits attributed to the exact Ley
   de Reforma Constitucional, Decreto 100, or Rectificación, and verify 100% byte-exact
   forward replay.
"""

from __future__ import annotations

import difflib
import json
import re
import sys
import unicodedata
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CACHE = ROOT / ".cache" / "bcn"
DATA = ROOT / "data"
HIST_DIR = DATA / "history"


class BcnHtmlParser(HTMLParser):
    """Extract clean paragraph text plus inline marginal notes from BCN get_norma_json HTML."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.skip_depth = 0
        self.paragraphs: list[str] = []
        self.cur: list[str] = []
        self.in_p = False
        self.in_note = False
        self.cur_note: list[str] = []
        self.notes: list[str] = []
        self.in_footnote = False
        self.cur_fn: list[str] = []
        self.footnotes: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        ad = dict(attrs)
        cls = (ad.get("class") or "").split()
        if tag == "span" and "n" in cls:
            self.skip_depth += 1
            if self.skip_depth == 1:
                self.in_note = True
                self.cur_note = []
            return
        if tag == "div" and ("rnp" in cls or "np" in cls):
            self.skip_depth += 1
            if self.skip_depth == 1 and "np" in cls:
                self.in_footnote = True
                self.cur_fn = []
            return
        if self.skip_depth > 0:
            if tag == "br" and self.in_note:
                self.cur_note.append(" | ")
            if tag in ("span", "div"):
                self.skip_depth += 1
            return
        if tag == "div" and "p" in cls:
            self.in_p = True
            self.cur = []

    def handle_endtag(self, tag: str) -> None:
        if self.skip_depth > 0:
            if tag in ("span", "div"):
                self.skip_depth -= 1
                if self.skip_depth == 0:
                    if self.in_note:
                        self.in_note = False
                        nt = re.sub(r"\s+", " ", "".join(self.cur_note).replace("\xa0", " ")).strip()
                        if nt:
                            self.notes.append(nt)
                    if self.in_footnote:
                        self.in_footnote = False
                        fn = re.sub(r"\s+", " ", "".join(self.cur_fn).replace("\xa0", " ")).strip()
                        if fn:
                            self.footnotes.append(fn)
            return
        if tag == "div" and self.in_p:
            text = "".join(self.cur).replace("\xa0", " ")
            text = re.sub(r"[ \t]+", " ", text).strip()
            if text:
                self.paragraphs.append(text)
            self.in_p = False
            self.cur = []

    def handle_data(self, data: str) -> None:
        if self.in_note:
            self.cur_note.append(data)
        elif self.in_footnote:
            self.cur_fn.append(data)
        elif self.skip_depth == 0 and self.in_p:
            self.cur.append(data)


def clean_html(raw_html: str) -> tuple[str, list[str], list[str]]:
    p = BcnHtmlParser()
    p.feed(raw_html or "")
    return "\n".join(p.paragraphs), p.notes, p.footnotes


def strip_accents(s: str) -> str:
    return "".join(
        c for c in unicodedata.normalize("NFD", s) if unicodedata.category(c) != "Mn"
    )


def core_word(token: str) -> str:
    s = strip_accents(token).lower()
    s = re.sub(r"(\d+)[°º]", r"\1", s)
    return re.sub(r"[^a-z0-9]", "", s)


WORD_RE = re.compile(r"[0-9A-Za-zÁÉÍÓÚÜÑáéíóúüñ]+[°º]?")


def tokenize_cells(text: str) -> tuple[str, list[tuple[str, str, str]]]:
    """Split text into (leading_nonword, [(core, word_surface, trailing_nonword), ...])."""
    matches = list(WORD_RE.finditer(text))
    if not matches:
        return text, []
    lead = text[: matches[0].start()]
    cells: list[tuple[str, str, str]] = []
    for idx, m in enumerate(matches):
        w = m.group(0)
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        post = text[m.end() : end]
        cells.append((core_word(w), w, post))
    return lead, cells


def core_seq(text: str | None) -> list[str] | None:
    if text is None:
        return None
    _, cells = tokenize_cells(text)
    return [c for c, _, _ in cells if c]


def project_typography_backward(older: str, newer: str) -> str:
    """Project `newer`'s exact spelling/accents/punctuation/newlines onto unchanged words of `older`.

    Guarantees:
    - If core_seq(older) == core_seq(newer), returns `newer` identically.
    - Every unchanged word run acquires `newer`'s exact surface text and inter-word separators,
      eliminating pure BCN digitization/reflow noise while preserving every real lexical change.
    """
    lead_o, cells_o = tokenize_cells(older)
    lead_n, cells_n = tokenize_cells(newer)
    co = [c for c, _, _ in cells_o]
    cn = [c for c, _, _ in cells_n]
    if co == cn:
        return newer

    sm = difflib.SequenceMatcher(None, co, cn, autojunk=False)
    opcodes = sm.get_opcodes()
    out: list[str] = [lead_n if (opcodes and opcodes[0][0] == "equal" and opcodes[0][1] == 0 and opcodes[0][3] == 0) else lead_o]

    for idx, (tag, i1, i2, j1, j2) in enumerate(opcodes):
        if tag == "equal":
            for k in range(i2 - i1):
                _, w_n, post_n = cells_n[j1 + k]
                _, _, post_o = cells_o[i1 + k]
                # Keep newer's trailing punctuation/newline for interior words of the equal run,
                # and also for the final word if the next opcode isn't a pure deletion/replacement boundary
                # that altered punctuation right after it; actually keep post_n when next op doesn't
                # immediately change the boundary punctuation, or keep post_o at the very boundary
                # only if it differs in sentence punctuation? Keeping post_n for interior and
                # post_o for the last token of an equal block before a non-equal block avoids
                # pulling punctuation from a later inserted clause back before it existed!
                is_last_in_block = (k == (i2 - i1) - 1)
                is_last_opcode = (idx == len(opcodes) - 1)
                if is_last_in_block and not is_last_opcode:
                    # Preserve older boundary punctuation unless it's just whitespace/newline drift
                    if post_o.strip() == post_n.strip():
                        out.append(w_n + post_n)
                    else:
                        out.append(w_n + post_o)
                else:
                    out.append(w_n + post_n)
        elif tag in ("replace", "delete"):
            for i in range(i1, i2):
                _, w_o, post_o = cells_o[i]
                out.append(w_o + post_o)
        # tag == "insert": present only in newer, not in older -> emit nothing

    return "".join(out)


def is_derogated_text(text: str) -> bool:
    t = text.strip()
    if len(t) > 100:
        return False
    return bool(
        re.match(
            r"(?i)^(?:art[ií]culo\s+[\w°º\s.-]+|[\w\s]+)[.:-]+\s*derogad[oa]\.?$",
            t,
        )
    )


ORDINAL_UNITS = {
    "primera": 1, "primero": 1,
    "segunda": 2, "segundo": 2,
    "tercera": 3, "tercero": 3,
    "cuarta": 4, "cuarto": 4,
    "quinta": 5, "quinto": 5,
    "sexta": 6, "sexto": 6,
    "septima": 7, "septimo": 7,
    "octava": 8, "octavo": 8,
    "novena": 9, "noveno": 9,
}
ORDINAL_TENS = {
    "decima": 10, "decimo": 10,
    "vigesima": 20, "vigesimo": 20,
    "trigesima": 30, "trigesimo": 30,
    "cuadragesima": 40, "cuadragesimo": 40,
    "quincuagesima": 50, "quincuagesimo": 50,
    "sexagesima": 60, "sexagesimo": 60,
}


def parse_spanish_ordinal(s: str) -> int | None:
    norm = strip_accents(s).lower()
    norm = re.sub(r"\b(disposicion|transitoria|transitorio|articulo)\b", " ", norm)
    norm = re.sub(r"[^a-z\s]", " ", norm)
    tokens = [t for t in norm.split() if t]
    if not tokens:
        return None
    joined = "".join(tokens)
    if joined in ("undecima", "undecimo", "decimaprimera", "decimoprimera"):
        return 11
    if joined in ("duodecima", "duodecimo", "decimasegunda", "decimosegunda"):
        return 12
    if joined in ("decimoctava", "decimoctavo"):
        return 18
    if len(tokens) == 1:
        w = tokens[0]
        if w in ORDINAL_UNITS:
            return ORDINAL_UNITS[w]
        if w in ORDINAL_TENS:
            return ORDINAL_TENS[w]
        for ten_w, ten_v in ORDINAL_TENS.items():
            if w.startswith(ten_w):
                rest = w[len(ten_w):]
                if rest in ORDINAL_UNITS:
                    return ten_v + ORDINAL_UNITS[rest]
            if ten_w.endswith("o") and w.startswith(ten_w[:-1] + "octav"):
                return ten_v + 8
        return None
    total = 0
    for w in tokens:
        if w in ORDINAL_TENS:
            total += ORDINAL_TENS[w]
        elif w in ORDINAL_UNITS:
            total += ORDINAL_UNITS[w]
        else:
            sub = parse_spanish_ordinal(w)
            if sub is not None:
                total += sub
    return total if total > 0 else None


def normalize_chapter_key(chapter_label: str) -> tuple[str, str]:
    cl = re.sub(r"\s+", " ", chapter_label).strip()
    low = strip_accents(cl).lower()
    if "transitoria" in low:
        return "Transitorias", "Disposiciones Transitorias"
    m = re.match(r"(?i)^cap[ií]tulo\s+([ivxlcdm]+(?:-[a-z])?)\b\s*(.*)$", cl)
    if m:
        roman = m.group(1).upper()
        rest = m.group(2).strip()
        return f"Cap{roman}", f"Capítulo {roman}" + (f" — {rest}" if rest else "")
    return "Otro", cl


def canonical_node_key(ename: str, chap_key: str, text: str) -> tuple[str, str, bool]:
    en = re.sub(r"\s+", " ", ename).strip()
    low = strip_accents(en).lower()
    is_trans = (chap_key == "Transitorias") or ("transitori" in low)

    if is_trans:
        ord_num = parse_spanish_ordinal(en)
        if ord_num is None:
            head = text.split("\n", 1)[0][:60]
            head = re.split(r"[.:-]", head, maxsplit=1)[0]
            ord_num = parse_spanish_ordinal(head)
        if ord_num is None:
            raise ValueError(f"Could not parse transitory ordinal from {en!r} / {text[:80]!r}")
        return f"T{ord_num}", f"Disposición Transitoria {ord_num}ª", True

    if "final" in low:
        return "Final", "Artículo Final", False

    m = re.search(r"(\d+)\s*(bis|ter|quater)?", low)
    if not m:
        m = re.search(r"art[ií]culo\s+(\d+)[°º]?\s*(bis|ter|quater)?", strip_accents(text[:60]).lower())
    if not m:
        raise ValueError(f"Could not parse article number from {en!r} / {text[:80]!r}")
    num = m.group(1)
    suf = m.group(2) or ""
    cid = f"{num}{suf}"
    disp = f"Artículo {num}" + (f" {suf}" if suf else "")
    return cid, disp, False


def parse_snapshot(path: Path) -> list[dict]:
    payload = json.loads(path.read_text(encoding="utf-8"))
    emap: dict[int, str] = {}

    def index_e(nodes: list[dict] | None) -> None:
        for e in nodes or []:
            emap[e.get("i")] = (e.get("n") or "").strip()
            index_e(e.get("h"))

    index_e(payload.get("estructura"))
    out: list[dict] = []

    def walk(nodes: list[dict] | None, top_chap: str = "", sub_title: str = "") -> None:
        for n in nodes or []:
            nid = n.get("i")
            ename = emap.get(nid, "")
            kids = n.get("h") or []
            cur_chap = top_chap
            cur_sub = sub_title
            if not cur_chap and re.match(r"(?i)^(cap[ií]tulo|disposiciones\s+transitorias)", ename):
                cur_chap = ename
            elif cur_chap and kids and ename:
                cur_sub = ename
            if kids:
                walk(kids, cur_chap, cur_sub)
            else:
                if ename in ("Encabezado", "Promulgación", "Promulgacion", "Título Final"):
                    continue
                text, notes, footnotes = clean_html(n.get("t", ""))
                if not text:
                    continue
                ckey, ctitle = normalize_chapter_key(cur_chap)
                cid, title, is_trans = canonical_node_key(ename, ckey, text)
                derog = is_derogated_text(text)
                out.append({
                    "idParte": nid,
                    "raw_name": ename,
                    "key": cid,
                    "title": title,
                    "chapter_key": ckey,
                    "chapter_title": ctitle,
                    "sub_title": cur_sub,
                    "is_trans": is_trans,
                    "derogated": derog,
                    "text": None if derog else text,
                    "raw_text": text,
                    "notes": notes,
                    "footnotes": footnotes,
                })

    walk(payload.get("html"))
    return out


def load_version_sources(norm_id: str) -> dict[str, list[dict]]:
    vdata = json.loads((CACHE / f"versiones_{norm_id}.json").read_text(encoding="utf-8"))
    vlist = vdata["Versiones"]["Version"]
    if isinstance(vlist, dict):
        vlist = [vlist]
    vlist = list(reversed(vlist))
    out: dict[str, list[dict]] = {}
    for idx, item in enumerate(vlist):
        d = item["@vigenteDesde"]
        if idx == 0:
            out[d] = []
            continue
        m = vlist[idx - 1].get("Modificatorias", {}).get("Modificatoria")
        if isinstance(m, dict):
            m = [m]
        mods = []
        for x in (m or []):
            tipo = (x.get("@tipoNorma") or "").strip().upper()
            nro = str(x.get("@nroNorma") or "").strip()
            idn = int(x.get("@idNorma") or 0)
            tit = (x.get("@titulo") or "").strip()
            if not tipo and not nro and d == "2000-04-29" and norm_id == "7129":
                tipo, nro, idn, tit = "LEY", "19671", 167310, "REFORMA CONSTITUCIONAL RELATIVA A EX PRESIDENTES DE LA REPÚBLICA"
            if tipo or nro:
                mods.append({"tipo": tipo, "nro": nro, "idNorma": idn, "titulo": tit})
        if not mods and norm_id == "7129" and d == "1999-11-04":
            mods.append({"tipo": "LEY", "nro": "19643", "idNorma": 146611, "titulo": "INTRODUCE MODIFICACIONES A LOS ARTICULOS 26, 27 Y 84"})
        out[d] = mods
    return out


def infer_source_from_notes(notes: list[str], fallback_mods: list[dict], date: str, norm_id: str) -> dict:
    if len(fallback_mods) == 1:
        m = fallback_mods[0]
        if m["tipo"] == "LEY" and m["nro"].isdigit():
            return {"kind": "reforma", "ley": int(m["nro"]), "label": f"Ley {m['nro']}", "sec": ""}
        if "RECTIF" in m["tipo"]:
            n = int(re.sub(r"\D", "", m["nro"]) or "0")
            return {"kind": "rectificacion", "num": n, "label": f"Rectificación {m['nro']}", "sec": ""}
        return {"kind": "instrument", "name": f"{m['tipo']} {m['nro']}".strip(), "label": f"{m['tipo']} {m['nro']}".strip(), "sec": ""}

    if len(fallback_mods) > 1:
        notes_digits = re.sub(r"\.", "", " ".join(notes))
        for m in fallback_mods:
            if m["nro"] and m["nro"] in notes_digits:
                if m["tipo"] == "LEY" and m["nro"].isdigit():
                    return {"kind": "reforma", "ley": int(m["nro"]), "label": f"Ley {m['nro']}", "sec": ""}
        m = fallback_mods[0]
        if m["tipo"] == "LEY" and m["nro"].isdigit():
            return {"kind": "reforma", "ley": int(m["nro"]), "label": f"Ley {m['nro']}", "sec": ""}

    if notes:
        ley_nums = re.findall(r"LEY\s*(?:N[°º]\s*)?(\d+(?:\.\d+)*)", " ".join(notes), re.I)
        if ley_nums:
            num = int(ley_nums[-1].replace(".", ""))
            return {"kind": "reforma", "ley": num, "label": f"Ley {num}", "sec": "vigencia diferida"}

    return {"kind": "instrument", "name": f"Vigencia {date}", "label": f"Vigencia {date}", "sec": ""}


TOKEN_SPLIT_RE = re.compile(r"\S+\s*|\s+")


def compute_splices(old: str, new: str) -> list[dict]:
    """Fast token-aligned diff producing minimal UTF-8-safe byte-offset splice ops."""
    if old == new:
        return []
    otoks = TOKEN_SPLIT_RE.findall(old)
    ntoks = TOKEN_SPLIT_RE.findall(new)
    sm = difflib.SequenceMatcher(None, otoks, ntoks, autojunk=False)
    opcodes = sm.get_opcodes()

    # Convert token opcodes to char offsets in old/new
    opos = [0]
    for t in otoks:
        opos.append(opos[-1] + len(t))
    npos = [0]
    for t in ntoks:
        npos.append(npos[-1] + len(t))

    hunks: list[tuple[int, int, int, int]] = []
    for tag, i1, i2, j1, j2 in opcodes:
        if tag == "equal":
            continue
        ci1, ci2, cj1, cj2 = opos[i1], opos[i2], npos[j1], npos[j2]
        # Trim common character prefix/suffix inside each hunk for tighter edits
        while ci1 < ci2 and cj1 < cj2 and old[ci1] == new[cj1]:
            ci1 += 1
            cj1 += 1
        while ci2 > ci1 and cj2 > cj1 and old[ci2 - 1] == new[cj2 - 1]:
            ci2 -= 1
            cj2 -= 1
        if ci1 == ci2 and cj1 == cj2:
            continue
        if hunks and (ci1 - hunks[-1][1]) <= 24 and (cj1 - hunks[-1][3]) <= 24:
            pi1, _, pj1, _ = hunks[-1]
            hunks[-1] = (pi1, ci2, pj1, cj2)
        else:
            hunks.append((ci1, ci2, cj1, cj2))

    changed_old = sum(i2 - i1 for i1, i2, _, _ in hunks)
    changed_new = sum(j2 - j1 for _, _, j1, j2 in hunks)
    if len(hunks) > 1 and (changed_old > 0.65 * max(1, len(old)) or changed_new > 0.65 * max(1, len(new))):
        p = 0
        lim = min(len(old), len(new))
        while p < lim and old[p] == new[p]:
            p += 1
        s = 0
        while s < (lim - p) and old[len(old) - 1 - s] == new[len(new) - 1 - s]:
            s += 1
        hunks = [(p, len(old) - s, p, len(new) - s)]

    ops: list[dict] = []
    cur = old
    delta_chars = 0
    for i1, i2, j1, j2 in hunks:
        ci1 = i1 + delta_chars
        ci2 = i2 + delta_chars
        old_piece = cur[ci1:ci2]
        new_piece = new[j1:j2]
        if old_piece == new_piece:
            continue
        byte_pos = len(cur[:ci1].encode("utf-8"))
        ops.append({
            "op": "splice",
            "pos": byte_pos,
            "old": old_piece,
            "new": new_piece,
        })
        cur = cur[:ci1] + new_piece + cur[ci2:]
        delta_chars += len(new_piece) - len(old_piece)

    assert cur == new, f"Splice reconstruction failed! len(cur)={len(cur)} != len(new)={len(new)}"
    return ops


def verify_byte_replay(adopted: str | None, edits: list[dict], today: str | None) -> None:
    cur: bytes | None = adopted.encode("utf-8") if adopted is not None else None
    last_day = 0
    for e in edits:
        day = e["day"]
        assert day >= last_day, f"Out-of-order edit date {day} < {last_day}"
        last_day = day
        op = e["op"]
        if op == "create":
            assert cur is None, f"create on existing text at {day}"
            cur = e["new"].encode("utf-8")
        elif op == "omit":
            assert cur is not None, f"omit on missing text at {day}"
            cur = None
        elif op == "splice":
            assert cur is not None, f"splice on missing text at {day}"
            pos = e["pos"]
            ob = e["old"].encode("utf-8")
            nb = e["new"].encode("utf-8")
            assert cur[pos:pos + len(ob)] == ob, f"splice mismatch at pos {pos} on {day}"
            cur = cur[:pos] + nb + cur[pos + len(ob):]
        else:
            raise ValueError(f"Unknown op {op}")
    expected = today.encode("utf-8") if today is not None else None
    assert cur == expected, "Final replayed bytes do not match today!"


def main() -> int:
    DATA.mkdir(parents=True, exist_ok=True)
    HIST_DIR.mkdir(parents=True, exist_ok=True)
    for old_f in HIST_DIR.glob("*.json"):
        old_f.unlink()

    mods_7129 = load_version_sources("7129")
    mods_242302 = load_version_sources("242302")

    snaps_7129_files = sorted((CACHE / "snapshots").glob("7129_*.json"))
    snaps_242302_files = sorted((CACHE / "snapshots").glob("242302_*.json"))

    snaps_7129: list[tuple[str, list[dict]]] = [
        (f.stem.split("_", 1)[1], parse_snapshot(f)) for f in snaps_7129_files
    ]
    snaps_242302: list[tuple[str, list[dict]]] = [
        (f.stem.split("_", 1)[1], parse_snapshot(f)) for f in snaps_242302_files
    ]

    last_7129 = snaps_7129[-1][1]
    first_242302 = snaps_242302[0][1]

    old_perm_alive = [x for x in last_7129 if not x["is_trans"] and not x["derogated"]]
    old_trans_alive = [x for x in last_7129 if x["is_trans"] and not x["derogated"]]
    new_perm_2005 = [x for x in first_242302 if not x["is_trans"]]
    new_trans_2005 = [x for x in first_242302 if x["is_trans"]]

    assert len(old_perm_alive) == len(new_perm_2005) == 129
    assert len(old_trans_alive) == len(new_trans_2005) == 20

    old_key_to_unified: dict[str, str] = {}
    concordance: list[dict] = []
    for o, n in zip(old_perm_alive, new_perm_2005):
        old_key_to_unified[o["key"]] = n["key"]
        concordance.append({"pre2005": o["key"], "post2005": n["key"], "kind": "permanent"})
    for o, n in zip(old_trans_alive, new_trans_2005):
        old_key_to_unified[o["key"]] = n["key"]
        concordance.append({"pre2005": o["key"], "post2005": n["key"], "kind": "transitory"})

    for _, items in snaps_7129:
        for it in items:
            k = it["key"]
            if k not in old_key_to_unified:
                old_key_to_unified[k] = f"P{k}"

    timeline: dict[str, list[tuple[str, str, dict | None]]] = {}
    meta: dict[str, dict] = {}
    order_keys: list[str] = []

    latest_242302 = snaps_242302[-1][1]
    for it in latest_242302:
        uk = it["key"]
        if uk not in meta:
            order_keys.append(uk)
            meta[uk] = {
                "id": uk,
                "title": it["title"],
                "chapter_key": it["chapter_key"],
                "chapter_title": it["chapter_title"],
                "sub_title": it["sub_title"],
                "is_trans": it["is_trans"],
                "in_242302": True,
                "pre2005_key": None,
            }

    for c in concordance:
        if c["post2005"] in meta:
            meta[c["post2005"]]["pre2005_key"] = c["pre2005"]

    for _, items in snaps_7129:
        for it in items:
            uk = old_key_to_unified[it["key"]]
            if uk not in meta:
                order_keys.append(uk)
                meta[uk] = {
                    "id": uk,
                    "title": f"{it['title']} (1980–2005)",
                    "chapter_key": "Pre2005",
                    "chapter_title": "Disposiciones derogadas antes del Decreto 100 (2005)",
                    "sub_title": it["chapter_title"],
                    "is_trans": it["is_trans"],
                    "in_242302": False,
                    "pre2005_key": it["key"],
                }

    for _, items in snaps_242302:
        for it in items:
            uk = it["key"]
            if uk not in meta:
                order_keys.append(uk)
                meta[uk] = {
                    "id": uk,
                    "title": it["title"],
                    "chapter_key": it["chapter_key"],
                    "chapter_title": it["chapter_title"],
                    "sub_title": it["sub_title"],
                    "is_trans": it["is_trans"],
                    "in_242302": True,
                    "pre2005_key": None,
                }

    for uk in order_keys:
        timeline[uk] = []

    for date_str, items in snaps_7129:
        by_uk = {old_key_to_unified[it["key"]]: it for it in items}
        for uk in order_keys:
            timeline[uk].append(("7129", date_str, by_uk.get(uk)))

    for date_str, items in snaps_242302:
        by_uk = {it["key"]: it for it in items}
        for uk in order_keys:
            timeline[uk].append(("242302", date_str, by_uk.get(uk)))

    articles_out: list[dict] = []
    total_edits = 0
    total_splices = 0
    total_creates = 0
    total_omits = 0
    typography_only_transitions = 0
    version_dates_all = [d for d, _ in snaps_7129] + [d for d, _ in snaps_242302]

    for uk in order_keys:
        tl = timeline[uk]
        assert tl[0][1] == "1980-08-11"

        # Step A: collect only substantively distinct versions (by normalized core word sequence)
        # Always anchor the very first state (1980-08-11) and keep exact final text if alive today.
        raw_states: list[tuple[str, str, str | None, dict | None]] = []
        for norm_id, date_str, item in tl:
            txt = item["text"] if item else None
            if not meta[uk]["in_242302"] and norm_id == "242302":
                txt = None
            raw_states.append((norm_id, date_str, txt, item))

        # Compress raw_states to substantive transitions only
        # Start from 1980-08-11
        substantive: list[list] = [[raw_states[0][0], raw_states[0][1], raw_states[0][2], raw_states[0][3]]]
        prev_core = core_seq(raw_states[0][2])
        for norm_id, date_str, txt, item in raw_states[1:]:
            cur_core = core_seq(txt)
            if cur_core == prev_core:
                if txt != substantive[-1][2]:
                    typography_only_transitions += 1
                    # Update the latest surface text of the current substantive era so the final era
                    # always holds the exact latest official 2026-04-16 BCN text!
                    substantive[-1][2] = txt
                continue
            substantive.append([norm_id, date_str, txt, item])
            prev_core = cur_core

        # Ensure final live text is byte-for-byte identical to the latest 2026-04-16 BCN text
        final_expected = raw_states[-1][2]
        assert substantive[-1][2] == final_expected

        # Step B: backward typography projection across substantive states!
        # Never modifies substantive[-1][2] (today's exact BCN 2026-04-16 text).
        for idx in range(len(substantive) - 2, -1, -1):
            older_txt = substantive[idx][2]
            newer_txt = substantive[idx + 1][2]
            if older_txt is not None and newer_txt is not None:
                substantive[idx][2] = project_typography_backward(older_txt, newer_txt)

        # Step C: generate exact byte-level edits between consecutive canonical states
        adopted_text: str | None = substantive[0][2]
        cur_text: str | None = adopted_text
        edits: list[dict] = []

        for norm_id, date_str, next_text, item in substantive[1:]:
            if next_text == cur_text:
                continue
            day_int = int(date_str.replace("-", ""))
            if norm_id == "242302" and date_str == "2005-09-22":
                src = {"kind": "decreto", "num": 100, "label": "Decreto 100 (Texto Refundido)", "sec": "refundido"}
            else:
                fallback = mods_7129.get(date_str, []) if norm_id == "7129" else mods_242302.get(date_str, [])
                notes = item["notes"] if item else []
                src = infer_source_from_notes(notes, fallback, date_str, norm_id)

            if cur_text is None and next_text is not None:
                edits.append({
                    "source": src,
                    "date": date_str,
                    "day": day_int,
                    "op": "create",
                    "new": next_text,
                })
                total_creates += 1
                total_edits += 1
            elif cur_text is not None and next_text is None:
                edits.append({
                    "source": src,
                    "date": date_str,
                    "day": day_int,
                    "op": "omit",
                })
                total_omits += 1
                total_edits += 1
            else:
                assert cur_text is not None and next_text is not None
                for sp in compute_splices(cur_text, next_text):
                    edits.append({
                        "source": src,
                        "date": date_str,
                        "day": day_int,
                        "op": "splice",
                        "pos": sp["pos"],
                        "old": sp["old"],
                        "new": sp["new"],
                    })
                    total_splices += 1
                    total_edits += 1

            cur_text = next_text

        assert cur_text == final_expected
        verify_byte_replay(adopted_text, edits, final_expected)

        latest_item = tl[-1][2]
        art_record = {
            **meta[uk],
            "adopted": adopted_text,
            "today": final_expected,
            "edit_count": len(edits),
            "edits": edits,
            "notes_today": latest_item["notes"] if latest_item else [],
            "footnotes_today": latest_item["footnotes"] if latest_item else [],
        }
        articles_out.append(art_record)
        (HIST_DIR / f"{uk}.json").write_text(
            json.dumps(art_record, indent=1, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )

    vinc_grouped = json.loads((CACHE / "vinc_242302_grouped.json").read_text(encoding="utf-8"))
    reforms_list = []
    for a in vinc_grouped.get("aciertos", []):
        reforms_list.append({
            "norma": (a.get("NORMA") or "").strip(),
            "idNorma": a.get("IDNORMA"),
            "fecha_publicacion": (a.get("FECHA_PUBLICACION") or "").strip(),
            "organismo": (a.get("ORGANISMO") or "").strip(),
            "titulo": re.sub(r"\s+", " ", (a.get("TITULO_NORMA") or "")).strip(),
        })

    latest_payload = json.loads(snaps_242302_files[-1].read_text(encoding="utf-8"))
    proyectos = []
    for group in latest_payload.get("proyectos") or []:
        for pl in group.get("pls") or []:
            enlace = pl.get("enlace") or ""
            m_bol = re.search(r"boletin_ini=([\d-]+)", enlace)
            proyectos.append({
                "boletin": m_bol.group(1) if m_bol else "",
                "info": re.sub(r"\s+", " ", pl.get("informacion") or "").strip(),
                "enlace": enlace,
            })

    (DATA / "concordance_2005.json").write_text(
        json.dumps(concordance, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    (DATA / "reforms.json").write_text(
        json.dumps({
            "total_reforms": len(reforms_list),
            "versions_7129": [d for d, _ in snaps_7129],
            "versions_242302": [d for d, _ in snaps_242302],
            "reforms": reforms_list,
        }, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    (DATA / "proyectos.json").write_text(
        json.dumps({"total": len(proyectos), "proyectos": proyectos}, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    index_rows = [
        {
            "id": a["id"],
            "title": a["title"],
            "chapter_key": a["chapter_key"],
            "chapter_title": a["chapter_title"],
            "is_trans": a["is_trans"],
            "in_242302": a["in_242302"],
            "pre2005_key": a["pre2005_key"],
            "existed_1980": a["adopted"] is not None,
            "in_force_today": a["today"] is not None,
            "edit_count": a["edit_count"],
            "words_1980": len(a["adopted"].split()) if a["adopted"] else 0,
            "words_today": len(a["today"].split()) if a["today"] else 0,
        }
        for a in articles_out
    ]
    (DATA / "index.json").write_text(
        json.dumps({
            "first_version": version_dates_all[0],
            "latest_version": version_dates_all[-1],
            "total_versions": len(version_dates_all),
            "total_provisions": len(articles_out),
            "in_force_today": sum(1 for a in articles_out if a["today"] is not None),
            "existed_1980": sum(1 for a in articles_out if a["adopted"] is not None),
            "unchanged_since_1980": sum(1 for a in articles_out if a["adopted"] is not None and a["edit_count"] == 0),
            "typography_only_transitions_filtered": typography_only_transitions,
            "total_edits": total_edits,
            "total_splices": total_splices,
            "total_creates": total_creates,
            "total_omits": total_omits,
            "articles": index_rows,
        }, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    print(f"parsed {len(articles_out)} provisions across {len(version_dates_all)} official versions")
    print(f"  in force today:      {sum(1 for a in articles_out if a['today'] is not None)}")
    print(f"  existed 1980:        {sum(1 for a in articles_out if a['adopted'] is not None)}")
    print(f"  unchanged since 1980:{sum(1 for a in articles_out if a['adopted'] is not None and a['edit_count'] == 0)}")
    print(f"  typography-only skipped: {typography_only_transitions}")
    print(f"  total edits:         {total_edits} (splice={total_splices}, create={total_creates}, omit={total_omits})")
    print("  byte-exact forward replay: 100% PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
