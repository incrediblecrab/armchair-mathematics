```python
from pathlib import Path
from fractions import Fraction
import os
import re
import shutil
import subprocess

root = Path.cwd()
docs = []
if root not in (Path(root.anchor), Path.home()):
    for directory, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if not d.startswith(".") and
                   d not in {"node_modules", "__pycache__", "venv", "site-packages"}]
        for name in names:
            p = Path(directory, name)
            if (not p.is_symlink() and p.suffix.lower() in {".pdf", ".txt", ".tex", ".html"}
                    and p.stat().st_size <= 16_000_000):
                docs.append(p)

title = "independent sets in triangle-free cubic planar graphs"
def normalize(s):
    return " ".join(s.lower().replace("ﬁ", "fi").replace("ﬂ", "fl")
                    .replace("–", "-").replace("‐", "-").replace("‑", "-").split())

found = False
for p in sorted(docs):
    if p.suffix.lower() == ".pdf":
        if shutil.which("pdftotext"):
            proc = subprocess.run(["pdftotext", "-layout", str(p), "-"],
                                  capture_output=True, timeout=30)
            if proc.returncode:
                print("Unreadable PDF:", p.relative_to(root))
                continue
            pages = proc.stdout.decode(errors="replace").split("\f")
        else:
            try:
                from pypdf import PdfReader
            except ImportError:
                print("PDF needs a text reader:", p.relative_to(root))
                continue
            pages = [page.extract_text() or "" for page in PdfReader(p).pages]
    else:
        pages = p.read_text(errors="replace").split("\f")

    head = normalize(" ".join(pages[:2]))[:4000]
    if title not in head or "heckman" not in head or "thomas" not in head:
        continue
    found = True
    print("Candidate primary source:", p.relative_to(root))
    for i, page in enumerate(pages, 1):
        lines = [line.strip() for line in page.splitlines() if line.strip()]
        for j, line in enumerate(lines):
            if (re.match(r"(theorem|conjecture|corollary)\b", line, re.I)
                    or re.search(r"fractional chromatic|fractional colo[u]?ring|maximum degree|subcubic", line, re.I)):
                print(f"File page {i}, line {j+1}:", " ".join(lines[j:j+3])[:320])
if not found:
    print("No identifiable HT06 primary text in the task directory; its page numbers are not verified.")

# A cubic completion suffices for the fractional clause: attach one fresh
# subdivided cube by a bridge for each missing unit of degree.
import networkx as nx
cap = nx.Graph()
cap.add_edges_from((u, u ^ (1 << k)) for u in range(8) for k in range(3))
cap.remove_edge(0, 1)
cap.add_edges_from([(0, 8), (8, 1)])
assert nx.check_planarity(cap)[0] and not any(nx.triangles(cap).values())
assert [cap.degree(v) for v in range(9)] == [3]*8 + [2]
sets = [s for s in range(1 << 9)
        if all(not ((s >> u) & (s >> v) & 1) for u, v in cap.edges)]
alpha = max(s.bit_count() for s in sets)
print("Single-port cap: vertices =", len(cap), "alpha =", alpha,
      "excess over 3n/8 =", alpha - Fraction(3*len(cap), 8))
print("A distribution on the completion restricts with unchanged original marginals;",
      "at q = 8/3 the exact demand is", 1 / Fraction(8, 3))
```
