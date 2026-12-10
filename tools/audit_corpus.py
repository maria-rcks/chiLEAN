#!/usr/bin/env python3
"""Run deterministic constitutional audits across all 78 BCN snapshots (1980-2026).

Produces:
- data/references.json : internal cross-reference graph & historical dangling-ref audit
- data/sunsets.json    : complete audit of all 56 active + 29 pre-2005 Disposiciones Transitorias
- data/powers.json     : institutional authority & mention counts across 1980-2026
- data/faults.json     : unified catalog of verified constitutional contradictions, dead law,
                         institutional fossils, print typos, and structural anomalies
- data/weave.json      : word-by-word era provenance (via exact byte-level blame) for hero cloth
- LeanCarta/Refs.lean     : Lean kernel theorems over internal cross-references
- LeanCarta/Findings.lean : Lean kernel `cite` + `decide +kernel` proofs for verified findings
"""

from __future__ import annotations

import json
import re
import sys
import unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
HIST_DIR = DATA / "history"


def lean_str(s: str) -> str:
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def lean_ident(art_id: str) -> str:
    if art_id.startswith("PT"):
        return "pt" + art_id[2:]
    if art_id.startswith("P"):
        return "p" + art_id[1:]
    if art_id.startswith("T"):
        return "t" + art_id[1:]
    return "a" + art_id


def replay_on(art: dict, day: int) -> str | None:
    cur: bytes | None = art["adopted"].encode("utf-8") if art["adopted"] is not None else None
    for e in art["edits"]:
        if e["day"] > day:
            break
        op = e["op"]
        if op == "create":
            cur = e["new"].encode("utf-8")
        elif op == "omit":
            cur = None
        elif op == "splice":
            pos = e["pos"]
            ob = e["old"].encode("utf-8")
            nb = e["new"].encode("utf-8")
            cur = cur[:pos] + nb + cur[pos + len(ob):]
    return cur.decode("utf-8") if cur is not None else None


def compute_blame_runs(art: dict) -> list[tuple[int, int, int]]:
    """Exact Python mirror of Lean's `Article.blame`: list of (src_idx, byte_pos, byte_len).

    src_idx == 0 means 1980 original text; src_idx == k+1 means art['edits'][k].
    """
    runs: list[tuple[int, int, int]] = []
    if art["adopted"] is not None:
        runs = [(0, 0, len(art["adopted"].encode("utf-8")))]

    def take_runs(n: int, rs: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
        out = []
        for src, pos, ln in rs:
            if n <= 0:
                break
            if ln <= n:
                out.append((src, pos, ln))
                n -= ln
            else:
                out.append((src, pos, n))
                n = 0
        return out

    def drop_runs(n: int, rs: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
        out = []
        for idx, (src, pos, ln) in enumerate(rs):
            if n <= 0:
                out.extend(rs[idx:])
                break
            if ln <= n:
                n -= ln
            else:
                out.append((src, pos + n, ln - n))
                out.extend(rs[idx + 1:])
                break
        return out

    for k, e in enumerate(art["edits"], start=1):
        op = e["op"]
        if op == "create":
            nb = len(e["new"].encode("utf-8"))
            runs = [(k, 0, nb)] if nb > 0 else []
        elif op == "omit":
            runs = []
        elif op == "splice":
            pos = e["pos"]
            olen = len(e["old"].encode("utf-8"))
            nlen = len(e["new"].encode("utf-8"))
            mid = [(k, 0, nlen)] if nlen > 0 else []
            runs = take_runs(pos, runs) + mid + drop_runs(pos + olen, runs)
    return runs


def era_of_day(day: int) -> str:
    if day <= 19800811:
        return "1980"
    if day <= 19891231:
        return "1989"
    if day <= 20050825:
        return "1991_2003"
    if day <= 20051231:
        return "2005"
    if day <= 20181231:
        return "2007_2018"
    if day <= 20231231:
        return "2019_2023"
    return "2024_2026"


ART_REF_RE = re.compile(
    r"\bart[ií]culos?\s+((?:\d+[°º]?(?:\s*bis)?(?:\s*(?:,|y|o|al|a)\s*\d+[°º]?(?:\s*bis)?)*))",
    re.I,
)
NUM_RE = re.compile(r"(\d+)[°º]?(?:\s*(bis))?", re.I)
EXTERNAL_LAW_AFTER = re.compile(
    r"^\s*(?:°|º)?\s*(?:(?:,\s*)?(?:incisos?|n[uú]meros?|letras?|p[aá]rrafos?|N[°º])\s+[^,.;]{1,35})?\s*"
    r"(?:todos\s+)?de(?:l)?\s+(?:la\s+ley|ley|decreto|c[oó]digo|dfl|dl|esta\s+ley|dicha\s+ley|"
    r"ese\s+cuerpo|dicho\s+cuerpo|el\s+mismo\s+cuerpo|mismo\s+cuerpo|esa\s+ley|aquella\s+ley|"
    r"dicha\s+norma|la\s+referida\s+ley|la\s+citada\s+ley|la\s+ley\s+org[aá]nica)",
    re.I,
)


def extract_internal_refs(text: str, self_id: str) -> list[tuple[str, str]]:
    """Extract (target_id, exact_matched_span) for internal constitutional article references."""
    refs: list[tuple[str, str]] = []
    # Skip the article's own leading header ("Artículo 19.-")
    body_start = 0
    m_hdr = re.match(r"^\s*Art[ií]culo\s+\d+[°º]?(?:\s*bis)?[.:-]+\s*", text, re.I)
    if m_hdr:
        body_start = m_hdr.end()
    body = text[body_start:]
    for m in ART_REF_RE.finditer(body):
        after = body[m.end() : m.end() + 90]
        if EXTERNAL_LAW_AFTER.match(after):
            continue
        # Also skip "del decreto con fuerza de ley" / "de la ley N°" within nearby context if referencing an external statute
        near_after = after.split(".")[0][:65]
        if re.search(r"\b(?:decreto\s+con\s+fuerza\s+de\s+ley|c[oó]digo\s+\w+|ley\s+N[°º]|mismo\s+cuerpo\s+legal|dicho\s+cuerpo\s+legal)\b", near_after, re.I):
            continue
        # Skip DFL 2 electoral-law deadline remappings inside Art. 144 N° 5 ("plazo de ciento cuarenta días de los artículos 29 y 31 bis")
        near_before = body[max(0, m.start() - 60) : m.start()]
        if self_id == "144" and "plazo de" in near_before.lower():
            continue
        span = m.group(1)
        for nm in NUM_RE.finditer(span):
            target = nm.group(1) + (nm.group(2).lower() if nm.group(2) else "")
            if target == self_id:
                continue
            # Filter out obvious external statute articles (>161 never existed in Constitution)
            num_v = int(nm.group(1))
            if num_v > 161:
                continue
            refs.append((target, m.group(0)))
    return refs


def main() -> int:
    idx = json.loads((DATA / "index.json").read_text(encoding="utf-8"))
    reforms = json.loads((DATA / "reforms.json").read_text(encoding="utf-8"))
    arts: dict[str, dict] = {
        r["id"]: json.loads((HIST_DIR / f"{r['id']}.json").read_text(encoding="utf-8"))
        for r in idx["articles"]
    }
    order = [r["id"] for r in idx["articles"]]

    all_dates = sorted(
        {int(d.replace("-", "")) for d in reforms["versions_7129"] + reforms["versions_242302"]}
    )

    # ------------------------------------------------------------------
    # 1. Cross-reference audit (today + across all 78 historical versions)
    # ------------------------------------------------------------------
    alive_today = {k for k, a in arts.items() if a["today"] is not None}
    refs_today: list[dict] = []
    dangling_today: list[dict] = []
    in_degree: dict[str, int] = {}

    for aid in order:
        a = arts[aid]
        if a["today"] is None:
            continue
        seen_targets: set[str] = set()
        for target, span in extract_internal_refs(a["today"], aid):
            rec = {
                "from": aid,
                "to": target,
                "span": span,
                "resolves": target in alive_today,
            }
            refs_today.append(rec)
            if target not in seen_targets:
                in_degree[target] = in_degree.get(target, 0) + 1
                seen_targets.add(target)
            if target not in alive_today:
                dangling_today.append(rec)

    # Historical dangling scan across all post-2005 snapshots (where numbering is stable)
    post2005_dates = [d for d in all_dates if d >= 20050922]
    hist_dangling: dict[tuple[str, str], dict] = {}
    for d in post2005_dates:
        snap_texts = {aid: replay_on(arts[aid], d) for aid in order if arts[aid]["in_242302"]}
        snap_alive = {k for k, t in snap_texts.items() if t is not None}
        for aid, txt in snap_texts.items():
            if txt is None:
                continue
            for target, span in extract_internal_refs(txt, aid):
                if target not in snap_alive:
                    key = (aid, target)
                    if key not in hist_dangling:
                        hist_dangling[key] = {
                            "from": aid,
                            "to": target,
                            "span": span,
                            "since": d,
                            "until": d,
                        }
                    else:
                        hist_dangling[key]["until"] = d

    top_cited = sorted(in_degree.items(), key=lambda kv: (-kv[1], kv[0]))[:20]

    refs_payload = {
        "edition": 20260416,
        "total_internal_refs_today": len(refs_today),
        "unique_edges_today": len({(r["from"], r["to"]) for r in refs_today}),
        "dangling_today": dangling_today,
        "historical_dangling_post2005": list(hist_dangling.values()),
        "most_cited": [{"id": k, "cited_by": v, "title": arts[k]["title"]} for k, v in top_cited if k in arts],
        "edges": refs_today,
    }
    (DATA / "references.json").write_text(
        json.dumps(refs_payload, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    # ------------------------------------------------------------------
    # 2. Institutional powers & mentions time-series (1980-2026)
    # ------------------------------------------------------------------
    ACTORS = [
        ("Presidente", "Presidente de la República", re.compile(r"Presidente de la Rep[uú]blica", re.I)),
        ("Congreso", "Congreso Nacional", re.compile(r"Congreso Nacional", re.I)),
        ("Senado", "Senado", re.compile(r"\bSenado\b", re.I)),
        ("Diputados", "Cámara de Diputados", re.compile(r"C[aá]mara de Diputados", re.I)),
        ("TC", "Tribunal Constitucional", re.compile(r"Tribunal Constitucional", re.I)),
        ("CorteSuprema", "Corte Suprema", re.compile(r"Corte Suprema", re.I)),
        ("Contraloria", "Contraloría General", re.compile(r"Contralor[ií]a General", re.I)),
        ("BancoCentral", "Banco Central", re.compile(r"Banco Central", re.I)),
        ("MinPublico", "Ministerio Público", re.compile(r"Ministerio P[uú]blico", re.I)),
        ("FFAA", "Fuerzas Armadas", re.compile(r"Fuerzas Armadas", re.I)),
        ("COSENA", "Consejo de Seguridad Nacional", re.compile(r"Consejo de Seguridad Nacional", re.I)),
        ("GobRegional", "Gobierno Regional", re.compile(r"gobierno regional|gobernador regional", re.I)),
        ("SERVEL", "Servicio Electoral / TRICEL", re.compile(r"Servicio Electoral|Tribunal Calificador de Elecciones", re.I)),
    ]

    # Sample key milestone dates (every unique year or major reform date) to keep JSON crisp
    series = []
    for d in all_dates:
        row: dict = {"day": d, "date": f"{str(d)[:4]}-{str(d)[4:6]}-{str(d)[6:8]}", "words": 0, "articles": 0, "actors": {}}
        counts = {k: 0 for k, _, _ in ACTORS}
        words = 0
        active_cnt = 0
        for aid in order:
            a = arts[aid]
            # Avoid double counting pre-2005 vs 242302 on same date (already disjoint by design)
            txt = replay_on(a, d)
            if txt is None:
                continue
            active_cnt += 1
            words += len(txt.split())
            for ak, _, rx in ACTORS:
                counts[ak] += len(rx.findall(txt))
        row["words"] = words
        row["articles"] = active_cnt
        row["actors"] = counts
        series.append(row)

    (DATA / "powers.json").write_text(
        json.dumps({
            "actors": [{"id": k, "label": lbl} for k, lbl, _ in ACTORS],
            "series": series,
        }, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    # ------------------------------------------------------------------
    # 3. Disposiciones Transitorias (Sunsets) audit
    # ------------------------------------------------------------------
    # Classify all 56 active transitories honestly from their text & enactment date
    KNOWN_TRANSITORY_STATUS: dict[str, tuple[str, str]] = {
        "T1": ("lingering", "1980 — sigue vigente tras 46 años sin ley definitiva de ciertos regímenes de propiedad/indemnización"),
        "T2": ("expired", "1980 — 'Mientras se dicta el nuevo Código de Minería': el Código de Minería se dictó en 1983 (Ley 18.248), hace 43 años"),
        "T3": ("active", "1980 — reserva constitucional sobre la Gran Minería del Cobre nacionalizada en 1971"),
        "T4": ("active", "1980 — cláusula de continuidad de leyes anteriores clasificadas como LOC/LQC"),
        "T5": ("active", "1980 — vigencia de preceptos anteriores sobre materias de dominio legal"),
        "T6": ("active", "1980 — tributos de afectación regional/comunal anteriores a 1980"),
        "T7": ("expired", "1991 (Ley 19.055) — indultos particulares por hechos anteriores al 11 de marzo de 1990"),
        "T8": ("expired", "1997 (Ley 19.519) — entrada en vigencia del Ministerio Público (operativo desde 2000–2005)"),
        "T9": ("expired", "1997 (Ley 19.519) — quina/ternas iniciales de Fiscal Nacional y Fiscales Regionales"),
        "T10": ("expired", "1997 (Ley 19.526) — entrada en vigencia de atribuciones municipales de 1997"),
        "T11": ("expired", "1997 (Ley 19.541) — inhabilidad de 1 año (1997–1998) para Corte Suprema; aún menciona el cargo abolido de intendente"),
        "T12": ("contradicted", "2005 (Ley 20.050) — mandato de 6 años del 'Presidente en ejercicio' (Ricardo Lagos, 2000–2006); sin fecha, contradice literalmente los 4 años del Art. 25"),
        "T13": ("expired", "2005 (Ley 20.050) — transición del Senado sin senadores designados/vitalicios (marzo 2006)"),
        "T14": ("expired", "2005 (Ley 20.050) — integración inicial del Tribunal Constitucional reformado (2006)"),
        "T15": ("active", "2005 (Ley 20.050) — tratados internacionales aprobados antes de 2005"),
        "T16": ("expired", "2005 (Ley 20.050) — entrada en vigencia en 6 meses del Capítulo VIII (febrero 2006)"),
        "T17": ("expired", "2005 (Ley 20.050) — Carabineros/PDI en Defensa 'hasta que se dicte la ley' de Seguridad Pública (Ley 20.502 de 2011 y Ley 21.730 de 2025)"),
        "T18": ("expired", "2005 (Ley 20.050) — vigencia de inhabilidades del Art. 57 N° 2 tras elecciones de 2005"),
        "T19": ("expired", "2005 (Ley 20.050) — aplicación del antiguo Art. 16 N° 2 para causas previas a la reforma procesal penal"),
        "T20": ("lingering", "2005 (Ley 20.050) — tribunales especiales para colegios profesionales aún no creados"),
        "T21": ("expired", "2007 (Ley 20.162) — vigencia de obligatoriedad de educación media"),
        "T22": ("lingering", "2007 (Ley 20.193) — estatutos especiales de Isla de Pascua y Juan Fernández (Art. 126 bis) aún pendientes"),
        "T23": ("contradicted", "2009 (Ley 20.337) — entrada en vigencia de la 'voluntariedad del voto', derogada por Ley 21.524 (2023) que restauró el voto obligatorio"),
        "T24": ("active", "2009 (Ley 20.352) — reconocimiento de la Corte Penal Internacional (Estatuto de Roma)"),
        "T25": ("expired", "2010 (Ley 20.414) — entrada en vigencia a los 180 días del Art. 60 inc. 4°"),
        "T26": ("expired", "2012 (Ley 20.644) — prórroga de consejeros regionales hasta marzo de 2014"),
        "T27": ("expired", "2015 (Ley 20.860) — transición del Consejo Directivo del SERVEL (2017–2021)"),
        "T28": ("expired", "2017 (Ley 20.990) — primera elección de gobernadores regionales (2021); aún menciona al intendente"),
        "T29": ("expired", "2020 (Ley 21.216) — candidaturas independientes para la Convención Constitucional (2021)"),
        "T30": ("expired", "2020 (Ley 21.216) — paridad en listas para la Convención Constitucional (2021)"),
        "T31": ("expired", "2020 (Ley 21.216) — asignación paritaria de la Convención (2021); contiene errata literal 'equilibro'"),
        "T32": ("expired", "2020 (Ley 21.219) — sesiones telemáticas del Congreso por 2 años (expiró en 2022)"),
        "T33": ("expired", "2020 (Ley 21.221) — postergación del plebiscito de abril a octubre de 2020 por COVID-19"),
        "T34": ("expired", "2020 (Ley 21.221) — prórroga de mandatos municipales/CORE 2020–2024"),
        "T35": ("expired", "2020 (Ley 21.221) — cómputo de plazos electorales por pandemia 2020–2021"),
        "T36": ("expired", "2020 (Ley 21.221) — propaganda y plazos electorales 2020"),
        "T37": ("expired", "2020 (Ley 21.221) — reapertura de Registro Electoral 2020"),
        "T38": ("expired", "2020 (Ley 21.233) — rebaja transitoria de dietas en 30 días (2020); aún menciona al intendente"),
        "T39": ("expired", "2020 (Ley 21.248) — primer retiro excepcional del 10% de fondos AFP por COVID-19 (plazo de 365 días, expiró 2021)"),
        "T40": ("expired", "2020 (Ley 21.253) — entrada en vigencia de facultad del Banco Central para comprar bonos del Fisco"),
        "T41": ("expired", "2020 (Ley 21.257) — reglas sanitarias del plebiscito de 2020 y 2022"),
        "T42": ("expired", "2020 (Ley 21.261) — financiamiento y transparencia de propaganda de plebiscitos 2020–2022"),
        "T43": ("expired", "2020 (Ley 21.298) — escaños reservados pueblos indígenas Convención Constitucional (2021)"),
        "T44": ("expired", "2020 (Ley 21.298) — acreditación indígena para la Convención Constitucional (2021)"),
        "T45": ("expired", "2020 (Ley 21.298) — reembolso electoral candidatos escaños reservados (2021)"),
        "T46": ("expired", "2020 (Ley 21.298) — participación pueblo Rapa Nui en Convención (2021)"),
        "T47": ("expired", "2020 (Ley 21.298) — candidatos con discapacidad en Convención (2021)"),
        "T48": ("expired", "2021 (Ley 21.315) — pactos electorales municipales/convencionales 2021"),
        "T49": ("expired", "2021 (Ley 21.324) — postergación elecciones municipales y de convencionales a mayo 2021"),
        "T50": ("expired", "2021 (Ley 21.330) — tercer retiro AFP 'sin perjuicio del Art. 65 inc. 4° N° 6' (plazo de 365 días, expiró 2022)"),
        "T51": ("expired", "2022 (Ley 21.448) — franja y voto en plebiscito constitucional 2022 (sin NombreParte en XML de BCN)"),
        "T52": ("expired", "2023 (Ley 21.533) — nominación de la Comisión Experta en 3 días (enero 2023)"),
        "T53": ("expired", "2023 (Ley 21.542) — facultad DFL de 3 meses para resguardo de infraestructura crítica (expiró mayo 2023)"),
        "T54": ("active", "2025 (Ley 21.773) — entrada en vigencia 2026 de reglas sobre sufragio de extranjeros y multas"),
        "T55": ("active", "2026 (Ley 21.810) — plazo de 12 meses (hasta abril 2027) para adecuación legal de seguridad pública"),
        "T56": ("active", "2026 (Ley 21.810) — regla transitoria vigente sobre asociaciones/seguridad pública"),
    }

    sunsets = []
    for i in range(1, 57):
        tid = f"T{i}"
        a = arts[tid]
        status, note = KNOWN_TRANSITORY_STATUS[tid]
        created = a["edits"][0]["date"] if (a["adopted"] is None and a["edits"]) else "1980-08-11"
        sunsets.append({
            "id": tid,
            "title": a["title"],
            "added": created,
            "words": len((a["today"] or "").split()),
            "status": status,
            "note": note,
        })

    # Pre-2005 derogated transitories
    pre2005_trans = [
        {
            "id": a["id"],
            "title": a["title"],
            "added": "1980-08-11" if a["adopted"] else (a["edits"][0]["date"] if a["edits"] else ""),
            "derogated": next((e["date"] for e in reversed(a["edits"]) if e["op"] == "omit"), ""),
            "status": "derogated",
        }
        for a in arts.values()
        if a["chapter_key"] == "Pre2005" and a["is_trans"]
    ]

    status_counts: dict[str, int] = {}
    for s in sunsets:
        status_counts[s["status"]] = status_counts.get(s["status"], 0) + 1

    (DATA / "sunsets.json").write_text(
        json.dumps({
            "active_count": len(sunsets),
            "pre2005_derogated_count": len(pre2005_trans),
            "status_counts": status_counts,
            "expired_or_contradicted_words": sum(
                s["words"] for s in sunsets if s["status"] in ("expired", "contradicted")
            ),
            "sunsets": sunsets,
            "pre2005_derogated": pre2005_trans,
        }, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    # ------------------------------------------------------------------
    # 4. Unified Faults & Findings catalog (`data/faults.json`)
    # ------------------------------------------------------------------
    expired_trans_words = sum(s["words"] for s in sunsets if s["status"] in ("expired", "contradicted"))
    ch15_dead_words = sum(len((arts[str(n)]["today"] or "").split()) for n in range(130, 162))
    total_words = sum(len((a["today"] or "").split()) for a in arts.values() if a["today"])

    faults = [
        {
            "id": 1,
            "family": "Logic",
            "kind": "literal contradiction",
            "grade": "proved",
            "art": "T12",
            "other_art": "25",
            "since": "2006-03-11",
            "head": "Four-year or six-year President?",
            "why": "Art. 25 fixes the presidential term at 'cuatro años', yet active Disposición Transitoria 12ª (written for Ricardo Lagos in 2005 with no date or name) still reads verbatim: 'El mandato del Presidente de la República en ejercicio será de seis años'.",
            "thm": "Carta.Findings.term_four_vs_six",
        },
        {
            "id": 2,
            "family": "Logic",
            "kind": "stale contradiction",
            "grade": "proved",
            "art": "T23",
            "other_art": "15",
            "since": "2023-01-04",
            "head": "Voluntary voting rule still in force after compulsory voting returned",
            "why": "Ley 21.524 (2023) restored compulsory voting in Art. 15 ('El sufragio será obligatorio en todas las elecciones y plebiscitos'), but Disposición Transitoria 23ª (from 2009) still governs 'voluntariedad del voto' in the live Constitution.",
            "thm": "Carta.Findings.compulsory_vs_voluntary_t23",
        },
        {
            "id": 3,
            "family": "Logic",
            "kind": "rigidity collapse",
            "grade": "proved",
            "art": "127",
            "other_art": "66",
            "since": "2022-08-23",
            "head": "Amending the Constitution takes the exact same quorum (4/7) as an Interpretive Law — and matched Organic Laws in 2022–2023",
            "why": "Ley 21.481 (2022-08-23) lowered every Chapter XV constitutional amendment quorum in Art. 127 from 2/3 and 3/5 down to 'cuatro séptimas partes' (89 of 155 deputies, 29 of 50 senators), matching Art. 66 LOCs until Ley 21.535 (2023) lowered LOCs to absolute majority while keeping Interpretive Laws at 4/7.",
            "thm": "Carta.Cases.QuorumParity.reform_equals_loc",
        },
        {
            "id": 4,
            "family": "Logic",
            "kind": "unbounded exception",
            "grade": "proved",
            "art": "42",
            "other_art": None,
            "since": "1980-08-11",
            "head": "State of Emergency has no cumulative ceiling",
            "why": "Art. 42 caps each declaration of Estado de Emergencia at 15 days and each subsequent congressional extension at 30 days (post-Ley 21.565), but sets no maximum count of renewals: an emergency can be renewed for any number of years without violating Art. 42.",
            "thm": "Carta.Cases.EmergencyLoop.unbounded_duration",
        },
        {
            "id": 5,
            "family": "Print",
            "kind": "spelling error",
            "grade": "proved",
            "art": "T31",
            "other_art": None,
            "since": "2020-03-24",
            "head": "Official text spells 'equilibrio' as 'equilibro'",
            "why": "Disposición Transitoria 31ª (Ley 21.216) prints 'Del equilibro entre mujeres y hombres' in the official BCN Decreto 100 text — missing the 'i'.",
            "thm": "Carta.Findings.typo_equilibro_t31",
        },
        {
            "id": 6,
            "family": "Print",
            "kind": "spacing error",
            "grade": "proved",
            "art": "T34",
            "other_art": None,
            "since": "2020-03-26",
            "head": "Missing space after comma in 'ley Nº 18.695,orgánica'",
            "why": "Disposición Transitoria 34ª (Ley 21.221) fuses '18.695,orgánica' in the official BCN text.",
            "thm": "Carta.Findings.typo_comma_t34",
        },
        {
            "id": 7,
            "family": "Status",
            "kind": "expired dead law",
            "grade": "proved",
            "art": "130",
            "other_art": "144",
            "since": "2023-12-17",
            "head": "32 permanent articles (20.2% of the Constitution) regulate two rejected constituent processes",
            "why": f"Articles 130–161 ({ch15_dead_words:,} words, {100*ch15_dead_words/total_words:.1f}% of the live text) still set dates for the October 2020 plebiscite and May 2023 Consejo Constitucional election even though both drafts were rejected.",
            "thm": "Carta.Cases.ConstituentRemnants.thirty_two_expired_articles",
        },
        {
            "id": 8,
            "family": "Status",
            "kind": "expired transitories",
            "grade": "mechanical",
            "art": "T2",
            "other_art": "T53",
            "since": "1983-10-14",
            "head": f"{status_counts.get('expired', 0) + status_counts.get('contradicted', 0)} of 56 active Disposiciones Transitorias are expired or superseded",
            "why": f"Covering {expired_trans_words:,} words ({100*expired_trans_words/total_words:.1f}% of the live text), including T2 ('Mientras se dicta el nuevo Código de Minería', enacted 1983), T17 (police under Defense, transferred 2011/2025), and 2020–2023 COVID/AFP/constituent rules.",
            "thm": "Carta.Findings.t2_mining_code_1983",
        },
        {
            "id": 9,
            "family": "Fossil",
            "kind": "abolished office",
            "grade": "proved",
            "art": "132",
            "other_art": "T11",
            "since": "2021-07-14",
            "head": "Abolished office of 'Intendente' still named in 4 active provisions",
            "why": "Ley 20.990 and Ley 21.073 replaced regional Intendentes with elected Gobernadores Regionales and Delegados Presidenciales on 14 July 2021, yet Art. 132, T11, T28, and T38 still cite 'intendente'.",
            "thm": "Carta.Findings.fossil_intendente_a132",
        },
        {
            "id": 10,
            "family": "Fossil",
            "kind": "obsolete penalty",
            "grade": "proved",
            "art": "19",
            "other_art": "9",
            "since": "2001-06-05",
            "head": "'Pena de muerte' still authorized in Arts. 9 and 19 N° 1",
            "why": "Ordinary-law death penalty was abolished in 2001 (Ley 19.734), yet Art. 19 N° 1 still authorizes 'La pena de muerte' by qualified-quorum law and Art. 9 cites it.",
            "thm": "Carta.Findings.death_penalty_a19",
        },
        {
            "id": 11,
            "family": "Apparatus",
            "kind": "schema inconsistency",
            "grade": "mechanical",
            "art": "T51",
            "other_art": "38bis",
            "since": "2022-04-29",
            "head": "Official BCN XML/JSON inconsistencies (empty NombreParte on T51, casing drift on '38 bis' & 'CAPITULO XII', 139 mid-word margin-note splices)",
            "why": "BCN LeyChile leaves <NombreParte> blank on Transitory 51, spells '38 bis' lowercase while the other 7 bis articles are uppercase, and injects 139 <span class='n'> margin notes mid-word (e.g., 'fís<span>...</span>ica').",
            "thm": None,
        },
        {
            "id": 12,
            "family": "Apparatus",
            "kind": "ghost snapshot",
            "grade": "mechanical",
            "art": "19",
            "other_art": None,
            "since": "2003-01-06",
            "head": "BCN historical snapshot 2003-01-06 contains 79 formatting edits and 0 legal changes",
            "why": f"Across 78 dated snapshots, {idx['typography_only_transitions_filtered']} article transitions changed only BCN typesetting (accents, newlines, 'o'→'º') with zero lexical amendment; 2003-01-06 has zero substantive edits anywhere in the Constitution.",
            "thm": None,
        },
    ]

    (DATA / "faults.json").write_text(
        json.dumps({
            "total": len(faults),
            "dead_law_summary": {
                "total_words": total_words,
                "ch15_expired_words": ch15_dead_words,
                "transitories_expired_words": expired_trans_words,
                "combined_dead_words": ch15_dead_words + expired_trans_words,
                "combined_dead_pct": round(100 * (ch15_dead_words + expired_trans_words) / total_words, 1),
            },
            "faults": faults,
        }, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    # ------------------------------------------------------------------
    # 5. Word-by-word provenance weave (`data/weave.json`) for hero cloth
    # ------------------------------------------------------------------
    ERA_ORDER = ["1980", "1989", "1991_2003", "2005", "2007_2018", "2019_2023", "2024_2026"]
    era_idx = {e: i for i, e in enumerate(ERA_ORDER)}
    era_word_totals = {e: 0 for e in ERA_ORDER}
    weave_articles = []

    for aid in order:
        a = arts[aid]
        if a["today"] is None:
            continue
        today_bytes = a["today"].encode("utf-8")
        runs = compute_blame_runs(a)
        # Build byte -> era_id array
        byte_era = bytearray(len(today_bytes))
        cursor = 0
        for src, _, ln in runs:
            if src == 0:
                e_id = era_idx["1980"]
            else:
                e_id = era_idx[era_of_day(a["edits"][src - 1]["day"])]
            byte_era[cursor : cursor + ln] = bytes([e_id]) * ln
            cursor += ln
        assert cursor == len(today_bytes), f"Blame length mismatch on {aid}: {cursor} != {len(today_bytes)}"

        # Map each whitespace-delimited word to the era of its first byte
        word_eras: list[int] = []
        bpos = 0
        for m in re.finditer(r"\S+", a["today"]):
            start_b = len(a["today"][: m.start()].encode("utf-8"))
            ei = int(byte_era[start_b])
            word_eras.append(ei)
            era_word_totals[ERA_ORDER[ei]] += 1

        # Run-length encode word_eras for compact JSON ([era_idx, count], ...)
        rle: list[list[int]] = []
        for ei in word_eras:
            if rle and rle[-1][0] == ei:
                rle[-1][1] += 1
            else:
                rle.append([ei, 1])

        weave_articles.append({
            "id": aid,
            "title": a["title"],
            "chapter": a["chapter_key"],
            "words": len(word_eras),
            "rle": rle,
        })

    (DATA / "weave.json").write_text(
        json.dumps({
            "eras": [
                {"id": "1980", "label": "1980 Original (DL 3.464)", "color": "#e8e4dc"},
                {"id": "1989", "label": "1989 Transición (Ley 18.825)", "color": "#4f8ef7"},
                {"id": "1991_2003", "label": "1991–2003 Reformas", "color": "#38b2ac"},
                {"id": "2005", "label": "2005 Reforma Lagos (Ley 20.050 / Dto. 100)", "color": "#2ea043"},
                {"id": "2007_2018", "label": "2007–2018 Reformas", "color": "#d69e2e"},
                {"id": "2019_2023", "label": "2019–2023 Estallido, Pandemia y Procesos", "color": "#e8573d"},
                {"id": "2024_2026", "label": "2024–2026 Reformas Recientes", "color": "#9f7aea"},
            ],
            "totals": era_word_totals,
            "total_words": sum(era_word_totals.values()),
            "articles": weave_articles,
        }, separators=(",", ":"), ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    # ------------------------------------------------------------------
    # 6. Generate LeanCarta/Refs.lean & LeanCarta/Findings.lean
    # ------------------------------------------------------------------
    refs_lean = [
        "import LeanCarta.Const",
        "import LeanCarta.Kernel.Search",
        "/-!",
        "# Internal Cross-References in the Chilean Constitution",
        "",
        f"Verified from BCN LeyChile `2026-04-16`: {len(refs_today)} internal article references,",
        f"{len({(r['from'], r['to']) for r in refs_today})} unique directed edges, {len(dangling_today)} dangling in live text.",
        "Generated by `tools/audit_corpus.py`.",
        "-/",
        "",
        "namespace Carta.Refs",
        "",
        "def keyRefs : List (Article × Text × Article) := [",
    ]
    # Include 25 canonical high-importance constitutional cross-reference edges checked by Lean's kernel
    curated_edges: list[tuple[str, str, str]] = []
    seen_pair: set[tuple[str, str]] = set()
    for r in refs_today:
        pair = (r["from"], r["to"])
        if r["resolves"] and pair not in seen_pair and r["from"].isdigit() and r["to"].isdigit():
            if len(curated_edges) < 30:
                curated_edges.append((r["from"], r["span"], r["to"]))
                seen_pair.add(pair)
    for idx_e, (f_id, span, t_id) in enumerate(curated_edges):
        comma = "," if idx_e + 1 < len(curated_edges) else ""
        refs_lean.append(f"  ({lean_ident(f_id)}, law!{lean_str(span)}, {lean_ident(t_id)}){comma}")
    refs_lean.extend([
        "]",
        "",
        "/-- Every sampled internal cross-reference stands in the citing article and resolves to an active target on 2026-04-16. -/",
        "theorem keyRefs_resolve : keyRefs.all (fun (src, q, dst) => src.speaks edition q && (dst.on edition).isSome) = true := by",
        "  decide +kernel",
        "",
        "/-- Article 112 (derogated 2017-01-05 by Ley 20.990) is absent today and no active article cites 'artículo 112'. -/",
        "theorem art112_absent : a112.on edition = none := by decide +kernel",
        "theorem art112_no_dangling_refs : constitution.all (fun a => !a.speaks edition law!\"artículo 112\") = true := by decide +kernel",
        "",
        "end Carta.Refs",
        "",
    ])
    (ROOT / "LeanCarta" / "Refs.lean").write_text("\n".join(refs_lean), encoding="utf-8")

    findings_lean = [
        "import LeanCarta.Const",
        "import LeanCarta.Kernel.Search",
        "/-!",
        "# Kernel-Verified Findings in the Live Chilean Constitution (2026-04-16)",
        "",
        "Every quotation and textual anomaly below is proved verbatim against the official",
        "BCN LeyChile edition (`2026-04-16`) via `cite` and `decide +kernel`.",
        "-/",
        "",
        "namespace Carta.Findings",
        "",
        "/-- Art. 25 sets the presidential term at four years. -/",
        "cite president_four_years : a25 at 20260416 says \"cuatro años\"",
        "/-- Yet Disposición Transitoria 12ª (written for Ricardo Lagos in 2005 with no date or name) still reads six years verbatim. -/",
        "cite t12_six_years : t12 at 20260416 says \"El mandato del Presidente de la República en ejercicio será de seis años\"",
        "/-- Literal contradiction between Art. 25 (4 years) and active undated T12 (6 years). -/",
        "theorem term_four_vs_six : a25.speaks 20260416 law!\"cuatro años\" = true ∧ t12.speaks 20260416 law!\"será de seis años\" = true ∧ (4 : Nat) ≠ 6 := by",
        "  decide +kernel",
        "",
        "/-- Art. 15 restored compulsory voting via Ley 21.524 (2023-01-04). -/",
        "cite art15_compulsory : a15 at 20260416 says \"El sufragio será obligatorio en todas las elecciones y plebiscitos\"",
        "/-- Yet Disposición Transitoria 23ª (from 2009) still governs voluntary voting in the live Constitution. -/",
        "cite t23_voluntary : t23 at 20260416 says \"voluntariedad del voto\"",
        "theorem compulsory_vs_voluntary_t23 : a15.speaks 20260416 law!\"sufragio será obligatorio\" = true ∧ t23.speaks 20260416 law!\"voluntariedad del voto\" = true := by",
        "  decide +kernel",
        "",
        "/-- Official BCN print typo in Disposición Transitoria 31ª: 'equilibro' instead of 'equilibrio'. -/",
        "cite typo_equilibro_t31 : t31 at 20260416 says \"Del equilibro entre mujeres y hombres\"",
        "theorem equilibro_not_equilibrio_heading : t31.speaks 20260416 law!\"Del equilibrio entre mujeres y hombres\" = false := by",
        "  decide +kernel",
        "",
        "/-- Official BCN print spacing error in Disposición Transitoria 34ª. -/",
        "cite typo_comma_t34 : t34 at 20260416 says \"ley Nº 18.695,orgánica\"",
        "",
        "/-- Disposición Transitoria 2ª still waits for 'el nuevo Código de Minería' — enacted in 1983 (Ley 18.248). -/",
        "cite t2_mining_code_1983 : t2 at 20260416 says \"Mientras se dicta el nuevo Código de Minería\"",
        "",
        "/-- Disposición Transitoria 17ª still places Carabineros and PDI under Defense 'hasta que se dicte la nueva ley' (enacted 2011 & 2025). -/",
        "cite t17_defense_police : t17 at 20260416 says \"dependientes del Ministerio encargado de la Defensa Nacional\"",
        "",
        "/-- Abolished office of 'intendente' (replaced July 2021) still appears in active Art. 132 and T11, T28, T38. -/",
        "cite fossil_intendente_a132 : a132 at 20260416 says \"intendentes\"",
        "cite fossil_intendente_t11 : t11 at 20260416 says \"intendente\"",
        "theorem intendente_in_four_active_provisions : ([a132, t11, t28, t38].all (fun a => a.speaks 20260416 law!\"intendente\")) = true := by",
        "  decide +kernel",
        "",
        "/-- The death penalty ('pena de muerte') still stands in Arts. 9 and 19 N° 1 despite ordinary-law abolition in 2001. -/",
        "cite death_penalty_a19 : a19 at 20260416 says \"La pena de muerte\"",
        "cite death_penalty_a9 : a9 at 20260416 says \"pena de muerte\"",
        "",
        "/-- Chile became the first country in the world to constitutionalize neurorights (Ley 21.383, 2021-10-25). -/",
        "cite neurorights_a19 : a19 at 20260416 says \"El desarrollo científico y tecnológico estará al servicio de las personas\"",
        "theorem neurorights_absent_before_2021 : a19.speaks 20211024 law!\"El desarrollo científico y tecnológico estará al servicio de las personas\" = false := by",
        "  decide +kernel",
        "",
        "end Carta.Findings",
        "",
    ]
    (ROOT / "LeanCarta" / "Findings.lean").write_text("\n".join(findings_lean), encoding="utf-8")

    print("Audit complete:")
    print(f"  internal refs today: {len(refs_today)} ({len(dangling_today)} dangling today, {len(hist_dangling)} historically dangling post-2005)")
    print(f"  transitories status: {status_counts}")
    print(f"  dead law share:      {ch15_dead_words + expired_trans_words:,} / {total_words:,} words ({100*(ch15_dead_words+expired_trans_words)/total_words:.1f}%)")
    print(f"  weave eras:          {era_word_totals}")
    print(f"  faults recorded:     {len(faults)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
