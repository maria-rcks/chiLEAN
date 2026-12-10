#!/usr/bin/env python3
"""Fetch official Chilean Constitution (1980-2026) snapshots and metadata from BCN LeyChile.

Downloads:
- Version lists for DL 3.464 (idNorma=7129, 1980-2005) and Decreto 100 (idNorma=242302, 2005-present)
- Every historical dated snapshot JSON via get_norma_json (78 versions total)
- All constitutional reform laws & per-article modification operations via get_vinculaciones
- Rectificaciones via get_vinculaciones
- Latest obtxml metadata for both norms

Writes raw payloads into .cache/bcn/ (gitignored) and records URL, byte length, and SHA-256
into data/MANIFEST.json.
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CACHE = ROOT / ".cache" / "bcn"
DATA = ROOT / "data"

USER_AGENT = "Mozilla/5.0 (compatible; LeanCarta/1.0; +https://www.bcn.cl/leychile)"

NORMS = {
    "7129": "Decreto Ley 3.464 (Constitución Política 1980, texto original y reformas hasta 2005)",
    "242302": "Decreto 100 (Texto refundido, coordinado y sistematizado, 2005-presente)",
}


def fetch_url(url: str, dest: Path, retries: int = 6) -> dict:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists() and dest.stat().st_size > 0:
        raw = dest.read_bytes()
    else:
        last_err: Exception | None = None
        raw = b""
        for attempt in range(retries):
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            try:
                with urllib.request.urlopen(req, timeout=60) as resp:
                    raw = resp.read()
                if len(raw) == 0:
                    raise RuntimeError(f"Empty response for {url}")
                dest.write_bytes(raw)
                break
            except Exception as err:  # noqa: BLE001
                last_err = err
                time.sleep(min(12.0, 1.5 * (attempt + 1)))
        else:
            raise RuntimeError(f"Failed to fetch {url}: {last_err}")

    return {
        "file": str(dest.relative_to(ROOT)),
        "url": url,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }


def main() -> int:
    CACHE.mkdir(parents=True, exist_ok=True)
    DATA.mkdir(parents=True, exist_ok=True)

    manifest: list[dict] = []

    # 1. Version lists for both norms
    versions_by_norm: dict[str, list[str]] = {}
    for norm_id in ("7129", "242302"):
        url = f"https://nuevo.leychile.cl/servicios/Consulta/get_versiones?idNorma={norm_id}&formato=json"
        dest = CACHE / f"versiones_{norm_id}.json"
        entry = fetch_url(url, dest)
        manifest.append(entry)
        payload = json.loads(dest.read_text(encoding="utf-8"))
        vlist = payload["Versiones"]["Version"]
        if isinstance(vlist, dict):
            vlist = [vlist]
        dates = sorted({v["@vigenteDesde"] for v in vlist})
        versions_by_norm[norm_id] = dates
        print(f"norm {norm_id}: {len(dates)} dated versions ({dates[0]} .. {dates[-1]})")

    # 2. Vinculaciones (grouped reform laws + rectificaciones + all ungrouped operations)
    vinc_grouped_url = (
        "https://nuevo.leychile.cl/servicios/Vinculaciones/get_vinculaciones"
        "?idNorma=242302&clase_vinculacion=modificacion&sentidoVinculacion=modifica_por"
        "&tipoAgrupacion=agrupar&itemsporpagina=200&npagina=1"
    )
    manifest.append(fetch_url(vinc_grouped_url, CACHE / "vinc_242302_grouped.json"))

    vinc_7129_url = (
        "https://nuevo.leychile.cl/servicios/Vinculaciones/get_vinculaciones"
        "?idNorma=7129&clase_vinculacion=modificacion&sentidoVinculacion=modifica_por"
        "&tipoAgrupacion=agrupar&itemsporpagina=200&npagina=1"
    )
    manifest.append(fetch_url(vinc_7129_url, CACHE / "vinc_7129_grouped.json"))

    vinc_rect_url = (
        "https://nuevo.leychile.cl/servicios/Vinculaciones/get_vinculaciones"
        "?idNorma=242302&clase_vinculacion=rectificacion&sentidoVinculacion=rectifica_por"
        "&tipoAgrupacion=agrupar&itemsporpagina=50&npagina=1"
    )
    manifest.append(fetch_url(vinc_rect_url, CACHE / "vinc_242302_rect.json"))

    # Fetch ungrouped modifications (paginated)
    first_page_url = (
        "https://nuevo.leychile.cl/servicios/Vinculaciones/get_vinculaciones"
        "?idNorma=242302&clase_vinculacion=modificacion&sentidoVinculacion=modifica_por"
        "&tipoAgrupacion=sin_agrupar&itemsporpagina=200&npagina=1"
    )
    first_dest = CACHE / "vinc_242302_ungrouped_p1.json"
    manifest.append(fetch_url(first_page_url, first_dest))
    total_ops = int(json.loads(first_dest.read_text(encoding="utf-8")).get("cantidadAciertos", 0))
    total_pages = max(1, (total_ops + 199) // 200)
    print(f"vinculaciones ungrouped: {total_ops} operations across {total_pages} pages")
    for page in range(2, total_pages + 1):
        u = (
            "https://nuevo.leychile.cl/servicios/Vinculaciones/get_vinculaciones"
            f"?idNorma=242302&clase_vinculacion=modificacion&sentidoVinculacion=modifica_por"
            f"&tipoAgrupacion=sin_agrupar&itemsporpagina=200&npagina={page}"
        )
        manifest.append(fetch_url(u, CACHE / f"vinc_242302_ungrouped_p{page}.json"))

    # 3. Latest obtxml metadata for both norms (used only for structural metadata, never raw text)
    for norm_id in ("7129", "242302"):
        manifest.append(
            fetch_url(
                f"https://www.leychile.cl/Consulta/obtxml?opt=7&idNorma={norm_id}",
                CACHE / f"obtxml_{norm_id}.xml",
            )
        )
    manifest.append(
        fetch_url(
            "https://www.leychile.cl/Consulta/obtxml?opt=9&idNorma=242302",
            CACHE / "opt9_242302.xml",
        )
    )

    # 4. All 78 historical dated snapshots in parallel
    jobs: list[tuple[str, Path]] = []
    for norm_id, dates in versions_by_norm.items():
        for d in dates:
            url = (
                f"https://nuevo.leychile.cl/servicios/Navegar/get_norma_json"
                f"?idNorma={norm_id}&idVersion={d}&agrupa_partes=1"
            )
            dest = CACHE / "snapshots" / f"{norm_id}_{d}.json"
            jobs.append((url, dest))

    print(f"fetching {len(jobs)} official historical snapshots...")
    snap_entries: list[dict] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        futs = {pool.submit(fetch_url, u, p): (u, p) for u, p in jobs}
        done = 0
        for fut in concurrent.futures.as_completed(futs):
            entry = fut.result()
            snap_entries.append(entry)
            done += 1
            if done % 15 == 0 or done == len(jobs):
                print(f"  snapshots: {done}/{len(jobs)}")

    snap_entries.sort(key=lambda e: e["file"])
    manifest.extend(snap_entries)

    manifest_obj = {
        "source": "Biblioteca del Congreso Nacional de Chile (BCN) — LeyChile",
        "norms": NORMS,
        "snapshot_counts": {k: len(v) for k, v in versions_by_norm.items()},
        "latest_version": versions_by_norm["242302"][-1],
        "first_version": versions_by_norm["7129"][0],
        "files": manifest,
    }
    (DATA / "MANIFEST.json").write_text(
        json.dumps(manifest_obj, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"wrote data/MANIFEST.json ({len(manifest)} sources verified)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
