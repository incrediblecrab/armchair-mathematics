```python
from pathlib import Path
from math import comb
from zipfile import ZipFile
from tarfile import open as open_tar
import os

for a, b in [(8, 4), (6, 6)]:
    N = (a - 1) * (2*b - 1) // 2
    n = N - 1
    print(f"{(a,b)}: target={N}, old order={n}, gaps={N}, "
          f"graph6 starts with {chr(63+n)!r}, length={1+(comb(n,2)+5)//6}")
    print("Subsets containing the insertion, per gap:",
          comb(n, a-1), "per red orientation;", comb(n, b-1), "blue")

def relevant(name):
    s = name.lower()
    return ("palt" in s and "cmon" in s) or any(
        t in s for t in ("parsed_graph", "ref-dih", "ref_dih", "graph6", ".g6", "supplement")
    )

root = Path.cwd()
print("Workspace entries:", sorted(p.name for p in root.iterdir())[:100])
for base, dirs, names in os.walk(root, followlinks=False):
    dirs[:] = [d for d in dirs if not d.startswith(".") and
               d not in {"node_modules", "__pycache__", "site-packages", "venv"}]
    for name in sorted(names):
        p = Path(base, name)
        if p.is_symlink():
            continue
        rel = p.relative_to(root).as_posix()
        if relevant(rel) and ("palt" not in rel.lower() or "cmon" in rel.lower()):
            print("Local supplementary candidate:", rel)
        if name.lower().endswith(".zip"):
            with ZipFile(p) as z:
                hits = [s for s in z.namelist() if relevant(s)]
                print("ZIP:", rel, "matching entries:", len(hits), hits[:30])
        elif name.lower().endswith((".tar", ".tar.gz", ".tgz", ".tar.xz")):
            with open_tar(p, "r:*") as t:
                hits = [m.name for m in t if relevant(m.name)]
                print("TAR:", rel, "matching entries:", len(hits), hits[:30])
```
