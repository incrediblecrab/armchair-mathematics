```python
from collections import Counter
from functools import lru_cache
from math import gcd, prod
from sympy import factorint

@lru_cache(None)
def factors(n):
    return tuple((int(p), int(e)) for p, e in factorint(n).items())

def root_period(u, v):
    s = abs(u*u - 2*u*v - v*v)
    q = 4*u*v*(u-v)*(u+v)
    f = Counter({2: 2})
    for z in (u, v, u-v, u+v):
        f.update(dict(factors(z)))
    assert gcd(s, q) == 1 and prod(p**e for p, e in f.items()) == q
    R, h = [0], 1
    for p, e in sorted(f.items()):
        d = p**e
        T = {s % d, -s % d}
        if p == 2:
            assert e >= 3
            T |= {(r + d//2) % d for r in T}
        inv = pow(h, -1, d)
        R = [r + h*(((t-r)*inv) % d) for r in R for t in T]
        h *= d
    R.sort()
    assert h == q and all(r*r % q == s*s % q for r in R)
    return q, R

def baseline_root(m):
    return 3*m - (2 if m % 2 else 1)

def check(u, v):
    q, R = root_period(u, v)
    H = len(R)
    assert H % 8 == 0
    E = R + [x+q for x in R] + [x+2*q for x in R]
    # For m=m0+nH the span in progression steps minus the benchmark
    # span is C+B*n+A*n*n. Later periods for the starting root only
    # increase the span. Checking m>=5 suffices since Q(6;24,1)=4.
    A = q - 3*H*H//8
    assert A > 0, (u, v, q, H)
    best = None
    small = []
    for m0 in range(5, H+5):
        b = baseline_root(m0)
        ref = (b*b-1)//24
        row = None
        for x, y in zip(R, E[m0-1:m0-1+H]):
            C = (y*y-x*x)//q - ref
            B = 2*y - H*b//4
            n = max(0, -((A+B)//(2*A)))
            gap = C + n*(B+n*A)
            item = (gap, m0+n*H, x, y+n*q)
            if row is None or item < row:
                row = item
        if best is None or row < best:
            best = row
        if q == 840 and m0 <= 12:
            small.append(row)
    gap, m, x, y = best
    N = 1 + (y*y-x*x)//q
    assert N - (1+(baseline_root(m)**2-1)//24) == gap
    return (gap, m, N, x, y, q, H, u, v), small

pairs = {(u, v) for u in range(2, 65) for v in range(1, u)
         if (u-v) % 2 and gcd(u, v) == 1}
pairs.update((u, 2) for u in range(3, 402, 2))
pell = {}
w, v = 1, 1
for t in range(2, 11):
    w, v = w+2*v, w+v
    pell[w+v, v] = t
pairs.update(pell)

seen, rows = set(), []
for u, v in sorted(pairs):
    s = abs(u*u - 2*u*v - v*v)
    q = 4*u*v*(u-v)*(u+v)
    key = (q, s*s % q)
    if q <= 24 or key in seen:
        continue
    seen.add(key)
    rec, small = check(u, v)
    rows.append(rec)
    if (u, v) in pell:
        print("Pell", pell[u, v], rec, flush=True)
    if q == 840 and s == 1:
        print("840 residue-block minima (gap,m,first_root,last_root):", small)

print("row fields: gap,m,N,first_root,last_root,q,H,u,v")
print("classes:", len(rows), "negative:", sum(r[0]<0 for r in rows),
      "zero:", sum(r[0]==0 for r in rows),
      "quadratics minimized:", sum(r[6]**2 for r in rows))
print("smallest all-length gaps:", sorted(rows)[:16])
print("strict candidates:", sorted(r for r in rows if r[0]<0)[:12])
```
