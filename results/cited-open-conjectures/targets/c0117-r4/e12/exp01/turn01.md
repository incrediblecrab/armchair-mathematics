```python
import os, sys, shutil, importlib.util
from ctypes.util import find_library

print("cwd:", os.listdir(".")[:60])
print("arithmetic:", {p: bool(importlib.util.find_spec(p)) for p in ("flint", "gmpy2", "sage", "sympy")})
print("libraries:", {p: find_library(p) for p in ("flint", "gmp", "gmpxx")})
print("compilers:", {p: shutil.which(p) for p in ("cc", "c++")})
```

