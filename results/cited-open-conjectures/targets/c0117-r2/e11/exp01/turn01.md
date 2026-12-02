```python
from pathlib import Path
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which

root = Path.cwd()
print("cwd:", root)
entries = sorted(root.iterdir(), key=lambda p: p.name)
print("entries:", len(entries))
for p in entries[:120]:
    print(p.name, p.stat().st_size if p.is_file() else "<dir>")
print("modules:", {m: bool(find_spec(m)) for m in ("flint", "gmpy2", "sage", "numba", "sympy")})
print("libraries:", {m: find_library(m) for m in ("flint", "gmp", "mpfr", "ntl", "pari")})
print("executables:", {m: which(m) for m in ("gcc", "g++", "gp", "sage")})
```
