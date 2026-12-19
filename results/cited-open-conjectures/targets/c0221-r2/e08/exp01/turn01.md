```python
from pathlib import Path
from importlib.util import find_spec
from itertools import product
from functools import lru_cache
import sys

print("Python:", sys.version.split()[0])
print("Working directory:", Path.cwd())
print("Local files:", sorted(str(p) for p in Path.cwd().glob("*"))[:100])
print("Optional exact backends:", {m: find_spec(m) is not None for m in ("flint", "gmpy2", "sage", "numba")})

@lru_cache(None)
def parts(n, k, cap):
    if k == 0:
        return ((),) if n == 0 else ()
    return tuple((a,) + b for a in range(min(n-k+1, cap), 0, -1)
                 for b in parts(n-a, k-1, a))

@lru_cache(None)
def kostka(lam, w):
    if not w:
        return int(not lam)
    if not lam:
        return int(not any(w))
    if len(lam) > len(w):
        return 0
    return sum(kostka(tuple(v for v in mu if v), w[:-1])
               for mu in product(*(range(b, a+1) for a,b in zip(lam, lam[1:]+(0,))))
               if sum(mu) == sum(lam)-w[-1])

for N in (15,18):
    shapes = sum((parts(N,k,N) for k in (3,4,5)), ())
    weights = [(3*a,3*b,3*c,1+3*d,2+3*e)
               for a,b,c,d,e in product(range((N-3)//3+1),repeat=5)
               if a+b+c+d+e==(N-3)//3]
    counts = [sum(kostka(lam,tuple(sorted(w))) for w in weights) for lam in shapes]
    print(N, "shapes", len(shapes), "weights",len(weights),
          "unprojected columns", sum(counts), "largest block", max(zip(counts,shapes)))
```

