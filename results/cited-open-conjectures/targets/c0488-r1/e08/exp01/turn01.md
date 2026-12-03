```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import tempfile
import numpy as np

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)

@lru_cache(None)
def ci(v, q=0):
    p = (1,)
    for j in range(v):
        p = mul(p, (1, 1) if j < q else (1, 1, 1))
    return p

@lru_cache(None)
def growth(i, x):
    if i == 0:
        raise ValueError("Macaulay degree must be positive")
    s, ans = x, 0
    for j in range(i, 0, -1):
        if not s:
            break
        k = j
        while comb(k+1, j) <= s:
            k += 1
        s -= comb(k, j)
        ans += comb(k+1, j+1)
    assert s == 0
    return ans - int(i >= 2 and x > 0)  # Corollary 2.12

def link(u, h):
    return tuple(x-y for x, y in zip(u, reversed(h), strict=True))

def trim(h):
    j = len(h)
    while j and h[j-1] == 0:
        j -= 1
    return h[:j]

@lru_cache(120000)
def basic(v, q, ht):
    u = ci(v, q)
    if len(ht) > len(u):
        return False
    h = ht + (0,) * (len(u)-len(ht))
    if any(not 0 <= x <= y for x, y in zip(h, u)):
        return False
    for g in (h, link(u, h)):
        if not any(g):
            continue
        if g[0] != 1 or any(g[i+1] > growth(i, g[i]) for i in range(1, len(g)-1)):
            return False
        e = g[1] if len(g) > 1 else 0
        if e < v:
            if not basic(e, max(0, q-v+e), trim(g)):
                return False
        elif v and not q and (g[2] if len(g) > 2 else 0) < comb(v+1, 2):
            if not basic(v, 1, trim(g)):
                return False
    return True

U = ci(5)
assert sum(U) == 243 and len(U) == 11

# Both lengths, 125 and 118, exceed 108. A linear relation caps length at 81.
# Two independent quadrics either are coprime (CI bound 2*2*3^3=108)
# or share a linear factor l (length <= 3^4+3^3=108 by splitting at l).
# Thus both vectors start (1,5,14 or 15) and end (...,0,0).
def edge(i, x, y):
    if y > growth(i, x):
        return False
    j = 9-i
    return U[i]-x <= growth(j, U[i+1]-y)

arms = [(1, 5, x, y, z)
        for x in (14, 15) for y in range(U[3]+1) for z in range(U[4]+1)
        if edge(1, 5, x) and edge(2, x, y) and edge(3, y, z)]
middle = {(x, y) for x in range(U[4]+1) for y in range(U[5]+1) if edge(4, x, y)}
right = [(b, sum(b), tuple(U[4-j]-b[4-j] for j in range(5)))
         for b in arms if U[2]+U[3]-b[2]-b[3] >= 7]
raw, keep = Counter(), []
for a in arms:
    const = 125 - sum(a) - sum(U[:5])
    for b, sb, tail in right:
        m = const + sb
        if (a[4], m) not in middle or (b[4], U[5]-m) not in middle:
            continue
        h = a + (m,) + tail
        t = sum(h[7:])
        raw[t] += 1
        if basic(5, 0, trim(h)):
            keep.append(h)

control = tuple(sum(p[i] if i < len(p) else 0 for p in
                    (ci(4), (0,)+ci(3), (0,0)+mul((1,1), ci(2))))
                for i in range(11))
assert sum(control) == 126 and sum(control[7:]) == 7
assert basic(5, 0, trim(control))
omega = sorted((x for x in product(range(4), repeat=6)
                if sum(x) == 3 and 3 not in x[1:5]), reverse=True)
w = omega[7]
print("omega'_8, H'_8:", w, sum(x*3**(4-i) for i,x in enumerate(w[:5])))
print("U:", U, "control and link:", control, link(U, control))
print("paired strict-growth slice by tail:", sorted(raw.items()), "total", sum(raw.values()))
print("after recursive CI, mixed-quadric and link bounds:",
      sorted(Counter(sum(h[7:]) for h in keep).items()), "total", len(keep))
print("by (a2, linked a2):", sorted(Counter((h[2], U[2]-h[8]) for h in keep).items()))
print("first vectors:", keep[:3])
out = Path(tempfile.mkdtemp(prefix="five-cubic-slice-")) / "slice.npz"
np.savez_compressed(out, h=np.array(keep, dtype=np.int16).reshape(-1, 11),
                    control=np.array(control, dtype=np.int16))
print("slice for subsequent layer tests:", out)
```
