```python
from pathlib import Path
import re
import shutil
import subprocess

# The previous dispatch failed; check for a generically named paper attachment.
markers = re.compile(r"2612\.01028|Proofs of eight conjectures|Olivia X\.?\s*M\.?\s+Yao", re.I)
headings = re.compile(r"^\s*(?:6[.\s]+Proof|Proof of Conjecture 1\.5|"
                      r"(?:Theorem|Lemma|Proposition|Corollary) 6\.\d+)", re.I)
checked = matched = 0
for folder in map(Path, (".", "papers", "files", "data")):
    if folder.is_symlink() or not folder.is_dir():
        continue
    for p in folder.iterdir():
        if p.is_symlink() or not p.is_file() or p.name.startswith("."):
            continue
        ext = p.suffix.lower()
        if ext not in {".pdf", ".txt", ".tex", ".md", ".html"} or p.stat().st_size > 16_000_000:
            continue
        checked += 1
        if ext == ".pdf":
            if not shutil.which("pdftotext"):
                print("PDF could not be inspected: pdftotext unavailable")
                continue
            run = subprocess.run(["pdftotext", "-layout", str(p.resolve()), "-"],
                                 capture_output=True, timeout=30)
            if run.returncode:
                print("PDF text extraction failed")
                continue
            text = run.stdout.decode(errors="replace")
        else:
            text = p.read_text(errors="replace")
        if not markers.search(text[:16000]):
            continue
        matched += 1
        print("Source:", p.name)
        for line in text.splitlines():
            if headings.match(line) or re.match(r"^\\section\*?\{", line):
                print(line.strip()[:160])
print("Documents checked:", checked, "Yao documents found:", matched)
```
