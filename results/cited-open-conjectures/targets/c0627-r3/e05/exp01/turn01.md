```python
from itertools import permutations
from math import comb

n, target, directions = 25, 15, 121
total = comb(n, target)
cutoff = (-total) // directions

# Coefficients are pairs (u,v) representing u + v*w, with w^2 = -1-w.
def fourier(a, b, c):
    p = [(1, 0)] + [(0, 0)] * target
    for residue, size in enumerate((a, b, c)):
        for _ in range(size):
            for j in range(target, 0, -1):
                u, v = p[j-1]
                x, y = ((u, v), (-v, u-v), (v-u, -u))[residue]
                s, t = p[j]
                p[j] = (s+x, t+y)
    u, v = p[target]
    return 2*u-v

profiles = []
examined = 0
for a in range(n, -1, -1):
    for b in range(min(a, n-a), -1, -1):
        c = n-a-b
        if not 0 <= c <= b:
            continue
        examined += 1
        B = fourier(a, b, c)
        splits = [(target-j-l, j, l) for j in range(b+1) for l in range(c+1)
                  if 0 <= target-j-l <= a and j % 3 == l % 3]
        assert all(i % 3 == j % 3 == l % 3 for i, j, l in splits)
        M = sum(comb(a,i)*comb(b,j)*comb(c,l) for i,j,l in splits)
        assert B == 3*M-total
        assert all(fourier(*p) == B for p in set(permutations((a,b,c))))
        if B <= cutoff:
            profiles.append((a,b,c,B,M,splits))

print("total, directions, cutoff, examined, retained:",
      total, directions, cutoff, examined, len(profiles))
for a,b,c,B,M,splits in profiles:
    print((a,b,c), "B =", B, "projected indexed count =", M,
          "admissible layer lengths =", splits)
```
