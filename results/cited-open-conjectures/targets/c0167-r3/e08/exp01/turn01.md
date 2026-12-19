```python
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
import hashlib
import os
import re
import tempfile

digest = "92096c71770b820ba8c8556ebe22159595b74fe740e16612cc1485c1ad31eb6e"
tag = re.compile(r"forest|preorder|certif|verif|randic|turn[\W_]*0?11|(?:^|\D)643(?:\D|$)|" + digest[:12], re.I)
root = Path.cwd().resolve()
hits = []
if root in {Path(root.anchor), Path.home().resolve(), Path(tempfile.gettempdir()).resolve()}:
    print("No task-specific working directory; not searching shared storage.")
else:
    for folder, dirs, names in os.walk(root, followlinks=False):
        rel = Path(folder).relative_to(root)
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and
                         d not in {"__pycache__", "node_modules", "venv", "site-packages"} and
                         not (Path(folder) / d).is_symlink())
        for name in sorted(names):
            p = Path(folder) / name
            if p.is_symlink() or not p.is_file():
                continue
            key = str(rel / name)
            size = p.stat().st_size
            tagged = bool(tag.search(key))
            text = p.suffix.lower() in {".py", ".txt", ".json", ".jsonl", ".md", ".ipynb"}
            if not tagged and not (text and size <= 8_000_000):
                continue
            data = p.read_bytes() if size <= 16_000_000 else None
            mentions = data is not None and digest.encode() in data
            if tagged or mentions:
                hits.append((key, size, "digest-mentioned" if mentions else "",
                             "raw-digest-match" if data is not None and hashlib.sha256(data).hexdigest() == digest else ""))
    print("Artifact leads (raw-file hash need not equal framed-preorder hash):", hits[:80])
    print("Total leads:", len(hits))

# Put s=n-1. The requested relaxation is exactly
# 2L < s <= m < L(L+1),  m/L-1 < t <= L.
# Indeed s>2L makes the displayed lower endpoint for t positive.
# At fixed L this means floor(2L)+2 <= n <= ceil(L(L+1))
# and n-1 <= m <= ceil(L(L+1))-1.
cut = F(57, 16)
for L in (cut, F(10), F(1800)):
    print("Seam", L, "2L =", 2*L, "L(L+1) =", L*(L+1))
    for side, label in ((-1, "immediately below"), (0, "at"), (1, "immediately above")):
        x, y = 2*L, L*(L+1)
        nmin = floor(x) + 2 - int(side < 0 and x.denominator == 1)
        nmax = ceil(y) + int(side > 0 and y.denominator == 1)
        if L < cut or (L == cut and side <= 0):
            nmin = max(nmin, 11)
        k = max(0, nmax - nmin + 1)
        print(label, "n =", (nmin, nmax), "m = n-1 through", nmax-1,
              "integer (n,m) pairs =", k*(k+1)//2)

# Independent count of discrete strata a low-range root cover must account
# for, unless an additional proved rejection is applied before making roots.
# For fixed n the supremum of L is u=min(10,(n-1)/2). Even if u is
# excluded, m<u(u+1) permits taking L sufficiently close to u from below.
strata = {}
for n in range(2, 111):
    u = min(F(10), F(n-1, 2))
    lower = cut if n <= 10 else F(1)
    if u > lower:
        count = max(0, ceil(u*(u+1)) - (n-1))
        if count:
            strata[n] = count
print("Outside residue, 1<=L<=10: distinct (n,m) strata =", sum(strata.values()),
      "; n range =", (min(strata), max(strata)), "; n<=10 strata =",
      {n: k for n, k in strata.items() if n <= 10})
```
