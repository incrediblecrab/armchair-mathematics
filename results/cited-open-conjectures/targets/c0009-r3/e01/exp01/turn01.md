```python
from pathlib import Path
from math import comb
import os
import re
import zipfile

for a in (7, 8):
    n = 7 * (a - 1) // 2
    print(f"a={a}, b=4, target n={n}: "
          f"{comb(n, 4)} sorted quadruples, "
          f"{comb(n, a)} sorted subsets per path orientation")

# Table 10 prints bounds, not edge sets. Look for its labeled supplementary
# data locally; do not generate a different witness and call it published.
root = Path.cwd()
skip = {".git", ".venv", "venv", "__pycache__", "node_modules", "site-packages"}
def relevant(s):
    return any(t in s.lower() for t in
               ("ref-dih-ram-num", "parsed_graph", "kissat_output", "palt",
                "graph6", ".g6", "table10", "table_10", "supplement", "seed"))

hits, candidates, archives = [], [], []
def inspect_name(s):
    if not relevant(s):
        return
    hits.append(s)
    nums = set(re.findall(r"\d+", s))
    if ({"7", "21"} <= nums or {"8", "24"} <= nums or
        (("table10" in s.lower() or "table_10" in s.lower()) and "ref" in s.lower())):
        candidates.append(s)

for folder, dirs, names in os.walk(root, followlinks=False):
    base = Path(folder)
    dirs[:] = [d for d in dirs if not d.startswith(".") and d not in skip
               and not (base / d).is_symlink()]
    if base == root and root in (Path(root.anchor), Path.home()):
        dirs[:] = [d for d in dirs if relevant(d) or d in {"data", "workspace"}]
    for name in names:
        p = base / name
        if p.is_symlink():
            continue
        rel = str(p.relative_to(root))
        inspect_name(rel)
        if p.suffix.lower() == ".zip" and (base == root or relevant(rel)):
            archives.append(p)

for p in archives:
    if zipfile.is_zipfile(p):
        with zipfile.ZipFile(p) as z:
            for name in z.namelist():
                inspect_name(f"{p.relative_to(root)}!{name}")

print("Supplementary-data filename matches:", len(hits))
print("Target-specific filename matches:", len(candidates))
for s in sorted(candidates or hits)[:30]:
    print(s)
if not hits:
    print("No locally identifiable published seed. The two bounds alone do not specify either repair instance.")
```
