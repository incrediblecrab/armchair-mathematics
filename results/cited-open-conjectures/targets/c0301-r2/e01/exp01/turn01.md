```python
from functools import cache
from itertools import combinations
from math import prod
import numpy as np

W = 20
levels = (3, 4, 6)
pairs = {k: ((k-3, 3, 0, 0, 0), (k-2, 1, 0, 0, 1)) for k in levels}

def shapes(rem, lo=1):
    if rem == 0:
        yield ()
    for d in range(lo, rem + 1):
        for m in range(1, rem // d + 1):
            for tail in shapes(rem - d*m, d + 1):
                yield ((d, m),) + tail

@cache
def splits(m, colors):
    if colors == 1:
        return ((m,),)
    return tuple((h,) + t for h in range(m + 1)
                 for t in splits(m - h, colors - 1))

def colored_arrays(shape):
    choices = [(d, np.asarray(splits(m, 4 - d % 2), dtype=np.int8))
               for d, m in shape]
    size = prod(len(s) for _, s in choices)
    f = np.zeros((size, 7, 14), dtype=np.int8)
    index = np.arange(size)
    for d, s in choices:
        f[:, d % 2::2, (d + 1)//2] = s[index % len(s)]
        index //= len(s)
    return f

def admissible(f, b):
    # Slot j denotes column 2j in rows 1,3,5,7 and 2j-1 in rows 2,4,6.
    boundary = (b[0], b[1], 0, b[2], 0, b[3], b[4])
    h = f[:, 0, :].copy()
    h[:, 0] += boundary[0]
    for r in range(1, 7):
        g = h.copy()
        dest = g[:, 1:] if r % 2 else g[:, :-1]
        np.maximum(h[:, :-1], h[:, 1:], out=dest)
        g += f[:, r, :]
        g[:, 0] += boundary[r]
        h = g
    return h.max(axis=1) <= sum(b)

def rhs(b):
    M = 2*sum(b) + 8
    lam = [sum(b[i:]) for i in range(5)]
    exps = sorted(a for i, j in combinations(range(1, 5), 2)
                  for a in (lam[i]-lam[j]-i+j, lam[i]+lam[j]+9-i-j))
    p = [1] + [0]*W
    for d in range(1, W + 1):
        e = 4*int(d % M == 0) - 3 - int(d % 2 == 0)
        for a in exps:
            e += int((d-a) % M == 0) + int((d+a) % M == 0)
        for _ in range(max(e, 0)):
            for t in range(W, d-1, -1):
                p[t] -= p[t-d]
        for _ in range(max(-e, 0)):
            for t in range(d, W+1):
                p[t] += p[t-d]
    return exps, p

counts = {k: np.zeros((3, W+1), dtype=np.int64) for k in levels}
seen = [0]*(W+1)
for N in range(W+1):
    for shape in shapes(N):
        f = colored_arrays(shape)
        seen[N] += len(f)
        for k, (U, V) in pairs.items():
            u, v = admissible(f, U), admissible(f, V)
            counts[k][:, N] += (u.sum(), v.sum(), (u & v).sum())

unrestricted = [1] + [0]*W
for d in range(1, W+1):
    for _ in range(4 - d % 2):
        for t in range(d, W+1):
            unrestricted[t] += unrestricted[t-d]
assert seen == unrestricted
print("Colored arrays tested per boundary:", sum(seen))
for k, (U, V) in pairs.items():
    exps, p = rhs(U)
    assert (exps, p) == rhs(V)
    u, v, both = counts[k].tolist()
    print("k =", k, "U =", U, "V =", V, "exponents =", exps)
    print("U counts:", u)
    print("V counts:", v)
    print("RHS:     ", p)
    print("First unequal sets (N, U-only, V-only):",
          next(((t, u[t]-both[t], v[t]-both[t]) for t in range(W+1)
                if both[t] != u[t] or both[t] != v[t]), None))
    print("First unequal counts (N, U, V, RHS):",
          next(((t, u[t], v[t], p[t]) for t in range(W+1)
                if not u[t] == v[t] == p[t]), None))
```
