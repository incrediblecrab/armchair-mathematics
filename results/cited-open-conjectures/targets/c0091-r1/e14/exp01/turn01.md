```python
import os, shutil, importlib.util
print("cwd", os.getcwd(), "files", os.listdir(".")[:100])
for t in ("g++","clang++","gcc","geng","nauty-geng","labelg","nauty-labelg","shortg","nauty-shortg","multig","nauty-multig","gengL","genreg"):
    print(t,shutil.which(t))
for t in ("pynauty","igraph","networkx","pysat","numpy"):
    print(t, bool(importlib.util.find_spec(t)))
```
