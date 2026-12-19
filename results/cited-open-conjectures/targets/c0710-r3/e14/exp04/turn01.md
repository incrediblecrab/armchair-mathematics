```python
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import gcd, isqrt, comb
from shutil import which
from importlib.util import find_spec

print("Workspace inputs:", sorted(p.name for p in Path.cwd().iterdir())[:100])
print("Arithmetic tools:", {n: which(n) for n in ("gp","sage","mwrank","g++","cc","Magma")})
print("Python modules:", {n: find_spec(n) is not None for n in
                          ("cypari2","sage","flint","numba","pysat","sympy")})

N = 57
hits = [i for i in range(N) if isqrt(1+24*i)**2 == 1+24*i]
print("Benchmark:", [(i,isqrt(1+24*i)) for i in hits])

# At the first index, write s=q/(a+q*i0).  The product of the other
# three normalized terms gives y^2=x(x-A)(x-B), x=cd(1+bs).
# Remove only square factors from the root differences, not twists.
squarepart = [1] * (N*N)
for h in range(2,N):
    for k in range(h*h,N*N,h*h):
        squarepart[k] = h
classes = Counter()
shapes = Counter()
for b,c,d in combinations(range(1,N),3):
    A,B = d*(c-b), c*(d-b)
    h = squarepart[gcd(A,B)]
    key = A//(h*h), B//(h*h)
    classes[key] += N-d
    shapes[key] += 1
assert sum(classes.values()) == comb(N,4)
print("Four-index normalization:",
      {"anchored_shapes": sum(shapes.values()), "models": len(classes),
       "placements": sum(classes.values()),
       "same_model_pairs": sum(comb(n,2) for n in classes.values()),
       "models_with_multiple_shapes": sum(n>1 for n in shapes.values())})
print("Most recurrent exact models:", classes.most_common(8))
```
