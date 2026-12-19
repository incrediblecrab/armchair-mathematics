```python
import os
import re
import shutil
import sys
from ctypes.util import find_library
from pathlib import Path

for name in ("gap", "gap.sh", "sage", "magma", "julia", "gp", "oscar"):
    if exe := shutil.which(name):
        print("Executable:", exe)
print("GAP shared library:", find_library("gap"))

# Look for data-only installations, including CTblLib in a package archive.
roots = [Path.cwd(), Path("/usr/share"), Path("/usr/local/share"),
         Path("/usr/lib"), Path("/usr/local/lib"), Path("/opt"),
         Path("/var/cache/apt/archives")]
roots += [Path(p) for p in sys.path if p.endswith(("site-packages", "dist-packages"))]
wanted = re.compile(
    r"ctbllib|ctosp|gap.character.tables|gap.core.*\.deb$|libgap|"
    r"^(?:ly|th|lyons|thompson)(?:\.|$)|sporadic|moonshine|"
    r"^(?:atlasrep|atlasofgroups|charactertables|character_tables|gap\.sh)$", re.I)
skip = {".git", "__pycache__", "node_modules", "Users", "home", "private",
        "sessions", "session-state"}
seen = set()
hits = []
for root in roots:
    if not root.is_dir() or root.resolve() == Path("/"):
        continue
    for base, dirs, files in os.walk(root, followlinks=False):
        if base in seen:
            dirs.clear()
            continue
        seen.add(base)
        dirs[:] = [d for d in dirs if d not in skip and not d.startswith(".")]
        for n in dirs + files:
            if wanted.search(n):
                hits.append(str(Path(base) / n))
print("Matching installed resources:", len(hits))
for p in sorted(hits, key=lambda p: (not bool(re.search("ctbllib|ctosp", p, re.I)), p))[:80]:
    print(p)
```
