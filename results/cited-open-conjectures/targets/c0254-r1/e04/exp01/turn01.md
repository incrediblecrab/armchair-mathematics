```python
import shutil
from importlib.util import find_spec

print("graph generators:", {s: shutil.which(s) for s in
      ("geng", "nauty-geng", "genreg", "genbg", "labelg", "nauty-labelg", "shortg")})
print("local libraries:", {s: bool(find_spec(s)) for s in
      ("pynauty", "igraph", "sage", "networkx", "pysat", "numba", "cffi")})
print("compilers:", {s: shutil.which(s) for s in ("cc", "c++")})
```
