```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import os

print("Local census inputs and workspace files:")
skip = {".git", ".venv", "venv", "__pycache__", "node_modules"}
found = 0
for root, dirs, files in os.walk("."):
    dirs[:] = sorted(d for d in dirs if d not in skip and not d.startswith("."))
    for name in sorted(files):
        p = Path(root, name)
        if p.is_symlink():
            continue
        if found < 100 or any(s in name.lower() for s in
                              ("census", "snark", "oddness", "graph6", ".g6", ".s6")):
            print(str(p), p.stat().st_size)
        found += 1
print("Total files:", found)
print("Local generators, canonical labellers, and proof checkers:")
for name in ("geng", "nauty-geng", "genreg", "snarkhunter", "labelg",
             "nauty-labelg", "shortg", "nauty-shortg", "dreadnaut",
             "bliss", "drat-trim", "gcc", "g++"):
    print(name, which(name))
print("Python modules:", {m: find_spec(m) is not None for m in
                          ("networkx", "pysat", "pynauty", "igraph", "numba")})
```
