#!/usr/bin/env python3
"""Package the arXiv and Hexagon self-contained pdfLaTeX source with main.tex at archive root."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
sources = sorted((root / "paper").glob("*.tex"))
if not any(p.name == "main.tex" for p in sources):
    raise SystemExit("Missing main.tex")
out = root / "dist" / "weighted-matching-tex.zip"
out.parent.mkdir(exist_ok=True)
with ZipFile(out, "w") as bundle:
    for src in sources:
        entry = ZipInfo(src.name, (1980, 1, 1, 0, 0, 0))
        entry.external_attr = 0o100644 << 16
        bundle.writestr(entry, src.read_bytes(), compress_type=ZIP_DEFLATED)
print(out)
