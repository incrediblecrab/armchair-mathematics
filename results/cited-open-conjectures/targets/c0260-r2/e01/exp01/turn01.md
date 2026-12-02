```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import os

# Look for a supplied census only in the task directory, not in other users' files.
root = Path.cwd()
print("Top-level task entries:", sorted(p.name for p in root.iterdir())[:100])
hits = []
for base, dirs, names in os.walk(root, followlinks=False):
    dirs[:] = [d for d in dirs if not d.startswith(".")
               and not (Path(base) / d).is_symlink()
               and d not in {"node_modules", "__pycache__", "venv"}]
    for name in names:
        p = Path(base) / name
        if p.is_symlink() or not p.is_file():
            continue
        rel = str(p.relative_to(root))
        if (any(s in rel.lower() for s in ("snark", "oddness", "census", "44"))
            or p.suffix.lower() in {".g6", ".s6", ".graph6", ".scd", ".mcode",
                                    ".gz", ".xz", ".bz2", ".zip", ".gml", ".graphml"}):
            hits.append((rel, p.stat().st_size))
print("Possible census inputs:", len(hits), sorted(hits)[:100])
print("Graph/construction tools:", {n: which(n) for n in
      ("snarkhunter", "geng", "labelg", "nauty-labelg", "shortg", "drat-trim")})
print("Python modules:", {n: find_spec(n) is not None for n in
      ("networkx", "pysat", "igraph", "pynauty", "sage")})
```
