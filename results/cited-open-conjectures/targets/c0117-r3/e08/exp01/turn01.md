```python
import sys, shutil, importlib.util
print(sys.version)
for pkg in ("sympy", "flint", "gmpy2", "numpy", "scipy"):
    print(pkg, bool(importlib.util.find_spec(pkg)))
for exe in ("g++", "sage", "gp"):
    print(exe, shutil.which(exe))
import ctypes.util
for lib in ("gmp", "flint"):
    print(lib, ctypes.util.find_library(lib))
```
