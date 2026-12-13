"""Scan project and verification Lean files for proof placeholders and axiom declarations."""
import re
from pathlib import Path


pattern = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide)\b"
    r"|^\s*((private|protected|unsafe|noncomputable)\s+)*axiom\s+"
)
sources = [Path("BNT.lean"), *sorted(Path("BNT").rglob("*.lean")),
           *sorted(Path("scripts").rglob("*.lean"))]
failed = False
for path in sources:
    for line_no, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if pattern.search(line):
            print(f"{path}:{line_no}: {line.strip()}")
            failed = True
if failed:
    raise SystemExit(1)
print(f"PASS: scanned {len(sources)} project and verification Lean sources.")
