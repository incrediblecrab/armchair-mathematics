```python
from itertools import product
from math import comb
from importlib.util import find_spec
from shutil import which
from ctypes.util import find_library
from sympy import primerange

n, N = 8201, 8198
row = [(-1)**j * comb(9, j) for j in range(10)]
masks = [v for v in product(range(2), repeat=10)
         if sum(c*b for c, b in zip(row, v)) % 911 == 0]
assert all(v == v[::-1] for v in masks)
print("911 stride masks:", len(masks))

# F(0)=0. The overlapping 4099- and 911-stride endpoint equalities
# give F(0..3)=F(8198..8201)=0000. Enumerate all remaining end bits.
short = [(-1)**j * comb(7, j) for j in range(8)]
ends = []
for a in product(range(2), repeat=7):
    L = (0,)*4 + a
    for b in product(range(2), repeat=7):
        R = b + (0,)*4  # R[i] = F(8191+i), not reflected
        if any(sum(c*(L[h+j]-R[h+j]) for j,c in enumerate(short)) % 8191
               for h in range(4)):
            continue
        if any(sum(L[h+j] + R[h+j+1] for j in (0,2,4,6)) % 2
               for h in range(4)):
            continue
        ends.append((''.join(map(str,L)), ''.join(map(str,R))))
print("exact normalized end words:", ends)

ps = list(reversed(list(primerange(n//2+1, n+1))))
gaps = [p-q for p,q in zip(ps, ps[1:])]
print("prefix primes:", len(ps), "last:", ps[-1])
print("gaps >=24, with two lookahead gaps:",
      [(ps[i], ps[i+1], g, gaps[i+1:i+3]) for i,g in enumerate(gaps) if g >= 24])
print("join backends:", {m:bool(find_spec(m)) for m in ("numba","fpylll","flint","numpy")})
print("native backends:", {b:which(b) for b in ("g++","fplll")},
      "libfplll:", find_library("fplll"))
```
