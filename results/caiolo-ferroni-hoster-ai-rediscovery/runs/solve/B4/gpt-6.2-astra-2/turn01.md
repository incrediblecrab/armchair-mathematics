```python
import os, sys, importlib.util
print("Python", sys.version.split()[0])
print({name: importlib.util.find_spec(name) is not None
       for name in ("numpy", "sympy", "scipy", "numba", "galois", "sage", "flint")})
print("Working directory entries:", os.listdir(".")[:20])
```
