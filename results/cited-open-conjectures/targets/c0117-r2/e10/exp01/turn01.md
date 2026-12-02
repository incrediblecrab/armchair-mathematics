```python
from pathlib import Path
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
import os

print("cwd:", Path.cwd())
for root, dirs, files in os.walk(".", followlinks=False):
    depth = len(Path(root).parts)
    if depth >= 3:
        dirs.clear()
    print(root, "dirs:", sorted(dirs)[:30],
          "files:", [(f, (Path(root)/f).stat().st_size) for f in sorted(files)[:40]])
    if depth == 0:
        dirs[:] = [d for d in dirs if not d.startswith(".")]
print("modules:", {m: find_spec(m) is not None for m in
                   ("flint", "gmpy2", "sage", "numba", "sympy")})
print("libraries:", {m: find_library(m) for m in ("flint", "gmp", "gmpxx", "ntl")})
print("compilers:", {m: which(m) for m in ("g++", "clang++")})
```

