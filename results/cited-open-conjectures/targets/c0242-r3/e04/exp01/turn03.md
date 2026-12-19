```python
from importlib.util import find_spec
from shutil import which
from ctypes.util import find_library
from sympy import primerange
import os

for s in ('fpylll', 'flint', 'z3', 'ortools', 'numba', 'cysignals'):
    print(s, bool(find_spec(s)))
for s in ('fplll', 'gp', 'gcc', 'g++', 'sage'):
    print(s, which(s))
for s in ('fplll', 'flint', 'gmp'):
    print("library", s, find_library(s))
print("join module persisted", os.path.isfile("vzgr_join_8247.py"))

for n in (8247,8252,8253):
    ends = [n-p for p in reversed(list(primerange(n-1750,n-2)))]
    centers = [n-2*p for p in reversed(list(primerange((n-1750)//2,n//2+1)))
               if n-2*p >= 3]
    print("n", n, "endpoint checkpoints around largest gaps:")
    for i in range(1,len(ends)):
        if ends[i]-ends[i-1]>=24:
            print("  ",ends[i-1:i+5], "intervening center widths minus one",
                  [h for h in centers if ends[i-1]<h<=ends[i]])
    print("center prime gaps >=20:",
          [(b,(b-a)//2) for a,b in zip(centers,centers[1:]) if b-a>=40])
```

