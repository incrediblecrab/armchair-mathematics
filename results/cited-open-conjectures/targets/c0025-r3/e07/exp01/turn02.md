```python
from pathlib import Path
from importlib.metadata import distributions
from shutil import which
import fnmatch
import os
import sys
import time

print("Other algebra executables:", {x: which(x) for x in
      ("magma", "julia", "Singular", "gp", "gap.sh", "MathKernel", "GAP") if which(x)})
print("Relevant installed distributions:", sorted(
    n for d in distributions() if (n := d.metadata.get("Name")) and
    any(s in n.lower() for s in ("ctbllib", "atlasrep", "libgap", "sporadic",
                                  "moonshine", "mmgroup", "sagemath", "oscar"))))

patterns = ("*ctbllib*", "gap-character-tables*", "ctosp*.tbl*", "ctofi*.tbl*",
            "ctprimar.tbl*", "*fi24*", "*f3plus*", "*f24p1*",
            "*atlasrep*", "atlasof*groups*", "*libgap*", "gap-core*.deb",
            "*moonshine*", "*mmgroup*", "gap.sh", "sage-gap", "sporatlas*")
roots = [Path.cwd(), Path(sys.prefix), Path("/usr/share"), Path("/usr/lib"),
         Path("/usr/local"), Path("/opt"), Path("/Applications"),
         Path("/var/cache/apt/archives"), Path("/var/cache/pacman/pkg"),
         Path("/usr/src"), Path("/nix/store")]
visited = set()
hits = set()
start = time.monotonic()
for root in roots:
    if not root.is_dir():
        continue
    for parent, dirs, files in os.walk(root, followlinks=False):
        if time.monotonic() - start > 100:
            break
        real = os.path.realpath(parent)
        if real in visited:
            dirs.clear()
            continue
        visited.add(real)
        for name in dirs + files:
            if any(fnmatch.fnmatchcase(name.lower(), pat) for pat in patterns):
                hits.add(str(Path(parent) / name))
        dirs[:] = [d for d in dirs if d not in
                   (".git", "__pycache__", "node_modules", ".Trash", "Users", "home", "private", "tmp")]
print("Matching public installation or task files:", sorted(hits)[:100])
print("Search time:", round(time.monotonic()-start, 1))
```
