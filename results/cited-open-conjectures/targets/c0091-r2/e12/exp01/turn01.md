```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import os, platform, tempfile

print("platform:", platform.platform(), "cwd:", Path.cwd())
for root, dirs, files in os.walk("."):
    dirs[:] = sorted(d for d in dirs if not d.startswith("."))
    print(root, "subdirs:", dirs[:30], "files:", sorted(files)[:50])
    if len(Path(root).parts) >= 2:
        dirs.clear()
print("tools:", {x: which(x) for x in
      ("gcc","g++","clang++","geng","nauty-geng","genreg","minibaum","shortg","nauty-shortg","dreadnaut","sage")})
print("modules:", {x: bool(find_spec(x)) for x in
      ("pysat","networkx","numpy","numba","igraph","pynauty","scipy","cffi","Cython")})
p = Path(tempfile.mkdtemp(prefix="q41theta-", dir="."))
print("experiment directory:", p.resolve())
```
