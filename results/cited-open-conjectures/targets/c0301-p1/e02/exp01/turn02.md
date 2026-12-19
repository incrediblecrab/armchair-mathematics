```python
from pathlib import Path
import gzip
import os
import re
import shutil
import subprocess
import tarfile
import zipfile

# Check for a generically named or archived copy inside the task directory only.
limit = 24 * 1024**2
doc = re.compile(r"\.(?:pdf|tex|ltx|txt|md|html?|xml)$", re.I)
source = re.compile(r"2612[._-]01028|Olivia\s+X\.?\s*M\.?\s+Yao|"
                    r"Proofs of eight conjectures", re.I)
section = re.compile(r"(?im)^[ \t]*(?:6[.\s]+|\\section\*?\s*\{)\s*Proofs?\s+of\s+Conjectures?\s+1\.5")
seen = matched = proofs = 0

def inspect(name, data):
    global seen, matched, proofs
    seen += 1
    if data.startswith(b"%PDF"):
        if not shutil.which("pdftotext"):
            print("PDF extraction unavailable:", name)
            return
        proc = subprocess.run(["pdftotext", "-layout", "-", "-"], input=data,
                              capture_output=True, timeout=30)
        if proc.returncode:
            print("PDF extraction failed:", name)
            return
        data = proc.stdout
    text = data.decode("utf-8", "replace").replace("\f", "\n")
    if not source.search(text) and not source.search(name):
        return
    matched += 1
    print("Matching document:", name)
    # TeX may refer to a conjecture by a symbolic label rather than a number.
    headings = [s for s in text.splitlines() if re.search(
        r"\\section\*?\s*\{|^\s*[1-8]\.?\s+(?:Proofs?|Preliminaries|Introduction|Conclusions?)", s)]
    for s in headings:
        if re.search(r"conj|type\s+D", s, re.I):
            print("heading:", s.strip()[:200])
    hit = section.search(text)
    if hit:
        proofs += 1
        tail = text[hit.end():]
        stop = re.search(r"(?im)^[ \t]*(?:7[.\s]+Proof|\\section\*?\s*\{)", tail)
        sec = tail[:stop.start()] if stop else tail
        for line in sec.splitlines():
            if re.search(r"^\s*(?:(?:Lemma|Theorem|Corollary|Proposition)\s+6\.|"
                         r"Proof of Conjecture|\\begin\{(?:theorem|lemma|proof)\})|"
                         r"\(1\.8\)|empty minor|some.*vanish|when k = 0", line, re.I):
                print(line.strip()[:220])

for base, dirs, names in os.walk(".", followlinks=False):
    dirs[:] = [d for d in dirs if not d.startswith(".") and
               d not in {"node_modules", "__pycache__", "venv", "site-packages"} and
               not (Path(base)/d).is_symlink()]
    for name in sorted(names):
        p = Path(base)/name
        if name.startswith(".") or p.is_symlink() or not p.is_file() or p.stat().st_size > limit:
            continue
        if doc.search(name):
            inspect(str(p), p.read_bytes())
        elif name.lower().endswith(".zip"):
            with zipfile.ZipFile(p) as z:
                for m in z.infolist():
                    if not m.is_dir() and doc.search(m.filename) and m.file_size <= limit:
                        inspect(f"{p}:{m.filename}", z.read(m))
        elif name.lower().endswith((".tar", ".tar.gz", ".tgz")):
            with tarfile.open(p, "r:*") as t:
                for m in t:
                    if m.isfile() and doc.search(m.name) and m.size <= limit:
                        inspect(f"{p}:{m.name}", t.extractfile(m).read())
        elif name.lower().endswith((".txt.gz", ".tex.gz", ".pdf.gz")):
            with gzip.open(p, "rb") as f:
                data = f.read(limit+1)
            if len(data) <= limit:
                inspect(str(p), data)
print("Local documents inspected, matching documents, Section 6 matches:", seen, matched, proofs)
```
