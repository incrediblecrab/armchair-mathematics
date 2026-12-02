```python
import os, shutil, importlib.util
print("Executables:", {s: shutil.which(s) for s in (
    "geng", "nauty-geng", "genreg", "shortg", "nauty-shortg", "g++", "clang++")})
print("Modules:", {s: bool(importlib.util.find_spec(s)) for s in (
    "pynauty", "igraph", "networkx", "pysat", "numba")})
print("Workspace:", os.listdir(".")[:50])
```
