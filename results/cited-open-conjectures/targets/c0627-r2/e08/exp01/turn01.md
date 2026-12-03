```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from pathlib import Path
from importlib.util import find_spec
from shutil import which

# Look for a reusable class table in the task directory only.
print("local class-table candidates:",
      [str(p) for p in Path(".").glob("*") if p.is_file()
       and (p.suffix in {".npz", ".npy", ".gz", ".bin", ".pkl", ".cpp", ".py"}
            or any(t in p.name.lower() for t in ("kernel", "class", "reps")) )][:100])
print("available:", {k: which(k) is not None for k in ("g++", "clang++", "dreadnaut")},
      {k: find_spec(k) is not None for k in ("numba", "igraph", "pynauty")})

def target(m, L):
    return 45-m <= L <= 45 or 22-m <= L <= m+1

# Off-anchor deficits total m-5. Keep exact support eleven: c_i >= 1.
deficits = list(combinations_with_replacement(range(8), 10))
for m in range(9, 18):
    ds = [d for d in deficits if sum(d) == m-5]
    caps = sorted({tuple(sorted((8-x)//3 for x in d)) for d in ds})
    minimal = [c for c in caps if not any(
        b != c and all(x <= y for x, y in zip(b, c)) for b in caps)]
    labeled = sum(factorial(10)//prod(factorial(v) for v in Counter(d).values())
                  for d in ds)
    print("m", m, "triple lengths", [t for t in range(1, 21) if target(m, 3*t)],
          "exact sorted/labeled caps", len(ds), labeled,
          "minimal sorted triple caps (#zeros,#ones,#twos)",
          [(c.count(0), c.count(1), c.count(2)) for c in minimal])

# Explicit first lift: translated anchor 0, then e_i and 3e_i, i=1,...,5.
# Its punctured ternary kernel is {0}^5 x F_3^5. At m=9 even its
# uncapped triples have length <=30, so an actual lift test is necessary.
m = 9
b = (4, 8, 8, 8, 8)
assert m + 5*8 + sum(b) == 85
dp = [1]
for bi in b:
    axis = [0]*(9+bi)
    for x, y in product(range(9), range(bi+1)):
        if (x + 3*y) % 9 == 0:
            axis[x+y] += comb(8, x)*comb(bi, y)
    nxt = [0]*(len(dp)+len(axis)-1)
    for i, u in enumerate(dp):
        for j, v in enumerate(axis):
            nxt[i+j] += u*v
    dp = nxt
layers = [(L, dp[L]) for L in range(46-m-1, 46)]
print("explicit lift: (off-anchor length, indexed count)", layers)
print("exact indexed N45 =", sum(comb(m, 45-L)*n for L, n in layers))
```
