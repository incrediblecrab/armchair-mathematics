```python
from math import comb
from fractions import Fraction as Q
from collections import Counter

n = 12
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def rot(x):
    return (x & ~1023) | ((x << 1) & 1023) | ((x >> 9) & 1)

orbits, seen = [], set()
for x in range(1 << n):
    if x in seen:
        continue
    orbit, y = [], x
    while y not in seen:
        orbit.append(y)
        seen.add(y)
        y = rot(y)
    orbits.append(orbit)

sizes = [[] for _ in range(n+1)]
for o in orbits:
    sizes[o[0].bit_count()].append(len(o))
possible = []
for layer in sizes:
    sums = {0}
    for size in layer:
        sums |= {s + size for s in sums}
    possible.append(sums)

candidates = []
for a in range(-3, 1):          # 0 <= B'(0) = 1-3a <= 12
    for s in range(-2, 1):      # 0 <= B'(1) = 1-5s <= 12, s=H(1)
        for b in range(-100, 101):
            # Layer 2 has count 11-22a-3b in [0,66], so this range is exhaustive.
            c = s-a-b
            coeff = [0, 1-3*a, 11*a-3*b, -8*a+11*b-3*c, -8*b+11*c, -8*c]
            A = tuple(sum(v*C(n-i,j-i) for i,v in enumerate(coeff)) for j in range(n+1))
            t = Q(3,8)
            d = 1+Q(15,8)*(a+b*t+c*t*t)
            if d*d > 5 and all(0 <= v <= C(n,j) for j,v in enumerate(A)):
                candidates.append(((a,b,c),d,A))
survivors = [item for item in candidates if all(v in possible[j] for j,v in enumerate(item[2]))]
print("orbits:", len(orbits), "polynomials:", len(candidates), "after orbit-size filter:", len(survivors))
for H,d,A in survivors:
    print(H, d, A)
```
