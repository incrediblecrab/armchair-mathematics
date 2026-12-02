```python
from pathlib import Path
import re
import shutil
import subprocess

# The previous recursive search was skipped. Check only local document/input
# directories, not a shared home or filesystem root.
cwd = Path.cwd()
docs = set()
suffixes = {".txt", ".tex", ".md", ".pdf"}
for p in cwd.iterdir():
    if p.suffix.lower() in suffixes and not p.is_symlink() and p.is_file():
        docs.add(p)
for name in ("papers", "sources", "references", "files", "data", "inputs", "mnt/data"):
    base = cwd / name
    if not base.is_dir() or base.resolve() != base:
        continue
    for p in base.rglob("*"):
        if (p.suffix.lower() in suffixes and not p.is_symlink()
                and p.is_file() and p.resolve().is_relative_to(base)):
            docs.add(p)

def text(p):
    if p.stat().st_size > 20_000_000:
        return ""
    if p.suffix.lower() != ".pdf":
        return p.read_text(errors="replace")
    tool = shutil.which("pdftotext")
    if tool:
        proc = subprocess.run([tool, "-layout", str(p), "-"], capture_output=True)
        if proc.returncode == 0:
            return proc.stdout.decode(errors="replace")
        print("PDF extraction failed:", p.name)
    else:
        print("No PDF extractor:", p.name)
    return ""

found = False
for p in sorted(docs):
    s = text(p)
    head = " ".join(s[:14000].lower().split())
    if not ("classification of zamolodchikov periodic cluster algebras" in head
            or "2510.18031" in head or p.name.lower() == "hand-checks.md"):
        continue
    found = True
    print("Candidate:", p.name, "opening:", " ".join(s[:300].split()))
    for page, chunk in enumerate(s.split("\f"), 1):
        flat = " ".join(chunk.split())
        hits = re.finditer(
            r"indecomposable|assume.{0,100}connected|connected.{0,100}(?:assume|throughout)"
            r"|(?:same|common) Coxeter number|homomesy conjecture|number of red mutations",
            flat, re.I)
        for hit in hits:
            print("page/block", page, flat[max(0, hit.start()-140):hit.end()+160])
if not found:
    print("No local copy of Chi25 or hand-checks identified in the checked document inputs.")
```
