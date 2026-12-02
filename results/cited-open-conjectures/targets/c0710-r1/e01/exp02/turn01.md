```python
from math import isqrt
import sympy as sp

k = sp.symbols("k", integer=True, nonnegative=True)

def root_block(q, period):
    roots = [x for x in range(1, q + 1) if (x*x - 1) % q == 0]
    block = [x for x in roots if x <= period]
    assert roots == [h + r for h in range(0, q, period) for r in block]
    return block

r = root_block(120, 30)
t = root_block(24, 12)
print("Root blocks (120, 24):", r, t)
print("First square gap at q=120:", r[1]**2 - r[0]**2)

for s, (u, v) in enumerate(zip(r, t, strict=True), 1):
    S = ((30*k + u)**2 - 1) / 120
    b = ((12*k + v)**2 - 1) / 24
    D = sp.expand(S - b)
    c = D.subs(k, 0)
    d = D.subs(k, 1) - c
    e = D.subs(k, 2) - c - 2*d
    assert sp.expand(D - c - d*k - e*k*(k-1)/2) == 0
    assert min(c, d, e) >= 0
    print(f"m=4k+{s}: S-b={D}; coefficients on (1,k,binom(k,2))={(c,d,e)}")

def index(m, q, period, block):
    h, i = divmod(m-1, len(block))
    return ((period*h + block[i])**2 - 1) // q

S13, b13 = index(13, 120, 30, r), index(13, 24, 12, t)
print("13th square indices (120, 24):", S13, b13)
for q in (120, 24):
    hits = [n for n in range(b13) if isqrt(1 + q*n)**2 == 1 + q*n]
    print(f"N={b13}, q={q}, a=1: Q={len(hits)}, indices={hits}")
```
