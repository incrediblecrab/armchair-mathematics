```python
from pathlib import Path
from math import comb
import os

print("Conjectured value:", (2*5 - 1)*(7 - 1)//2)
print("Deletion pairs:", comb(29, 2))
print("Subsets per independent check:", comb(27, 5), comb(27, 7))

cwd = Path.cwd()
broad = cwd in (Path(cwd.anchor), Path.home())
repo_dirs = {"ord-ram-num", "ord-ram-num-main", "ord-ram-num-master",
             "parsed_graphs", "kissat_output", "generated_tables"}
hits = []
for base, dirs, files in os.walk(cwd, followlinks=False):
    p = Path(base)
    dirs[:] = [d for d in dirs if not d.startswith(".")
               and not (p/d).is_symlink()
               and (not broad or p != cwd or d in repo_dirs)]
    for d in dirs:
        if d.lower() in repo_dirs:
            hits.append(str((p/d).relative_to(cwd)) + "/")
    for f in files:
        s = f.lower()
        if (s.endswith((".g6", ".graph6")) or
            any(t in s for t in ("ramsey", "ord-ram", "ord_ram", "2604.16188",
                                 "witness", "table15", "table_15", "parsed_graph",
                                 "clique", "complete", "ap7", "k5"))):
            if not (p/f).is_symlink():
                hits.append(str((p/f).relative_to(cwd)))
print("Local supplementary-data candidates:", len(hits))
for h in sorted(hits, key=lambda h: (not any(t in h.lower() for t in
                          ("5_7", "5-7", "k5", "ap7", "table15", "table_15")), len(h), h))[:50]:
    print(h)
```
