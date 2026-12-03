```python
from pathlib import Path
from importlib.metadata import distributions
from ctypes.util import find_library
from shutil import which
from fractions import Fraction

print("Group-data packages:", sorted(
    name for d in distributions() if (name := d.metadata.get("Name"))
    and any(k in name.lower() for k in ("atlas", "gap", "sage", "group", "nauty", "algebra", "flint"))
))
print("Libraries:", {s: find_library(s) for s in ("gap", "gap-core", "pari", "giac", "nauty")})
print("Other tools:", {s: which(s) for s in ("gphelp", "Singular", "M2", "g++", "geng", "bliss")})

patterns = ("*ctbllib*", "*atlasrep*", "*primgrp*", "*tomlib*", "*gap-core*",
            "*libgap*", "*ctospora*", "*2058*", "*hegroup*", "*hegraph*")
for root in (Path.cwd(), Path("/usr/share"), Path("/usr/local/share"),
             Path("/opt/share"), Path("/var/cache/apt/archives")):
    if root.is_dir():
        import os, fnmatch
        hits = []
        for parent, dirs, files in os.walk(root, followlinks=False):
            dirs[:] = [d for d in dirs if not d.startswith(".") and
                       d not in ("node_modules", "__pycache__", "locale", "icons", "fonts")]
            for name in dirs + files:
                if any(fnmatch.fnmatchcase(name.lower(), p) for p in patterns):
                    hits.append(str(Path(parent) / name))
        print("Relevant data in", root, hits[:100])
for root in (Path("/usr/lib"), Path("/usr/local/lib"), Path("/opt")):
    if root.is_dir():
        print("CAS installations in", root, [p.name for p in root.iterdir()
              if any(k in p.name.lower() for k in ("gap", "sage", "magma", "julia", "pari"))])

N, n = 4030387200, 2058
print("Largest counterexample D:", (89*N - 1)//325)
print("Subdegrees and required two-point stabilizer orders:",
      [(k, N//(n*k)) for k in (1, 136, 136, 425, 1360)])
assert sum((1, 136, 136, 425, 1360)) == n
```
