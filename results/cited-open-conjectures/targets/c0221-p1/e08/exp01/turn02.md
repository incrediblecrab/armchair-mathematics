```python
from pathlib import Path
import sys, time, shutil, importlib.util
sys.path.insert(0, str(Path.cwd()))
print("saved module:", Path("marks21_exp.py").is_file(), flush=True)
from marks21_exp import screen

print("optional:", {x: importlib.util.find_spec(x) is not None
                    for x in ("flint", "numba", "cffi")},
      "compiler:", shutil.which("g++"), flush=True)
start = time.monotonic()
for r, m in [((0,0,1,2),3), ((0,1,2,2),3),
             ((0,1,2,7),11), ((0,1,5,17),37)]:
    for B in range(3,7):
        sample = [screen(r,m,B,q) for q in (0,1,83)]
        if r == (0,1,2,2) and B == 3:
            assert sample == [screen(r,m,B,q,True) for q in (0,1,83)]
        print(r, m, B, "(columns,pure-null,full-null) at q=0,1,83:",
              sample, flush=True)
print("seconds", round(time.monotonic()-start,2))
```
