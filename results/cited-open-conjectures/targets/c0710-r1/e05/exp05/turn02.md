```python
from math import gcd
from collections import Counter
from functools import lru_cache
from sympy.ntheory import sqrt_mod

# Rebuild a 13-root harvest: every unit square class through q=2048,
# then the class of 1 for every remaining q through 100000.
# Keep span 57 as a control; only span <=56 wins.
cap = 57
stats = [Counter(), Counter()]
passed = {}

@lru_cache(maxsize=16384)
def determinant_filter(E):
    W = E[-1]
    need = (W*(W+1) + cap-1)//cap
    C = 0
    for j in range(1, len(E)):
        f = E[j]
        for i in range(j):
            e = E[i]
            C = gcd(C, e*f*(f-e))
            if C < need:
                return 0
    return C

def harvest(q, xs, bucket):
    st = stats[bucket]
    R = len(xs)
    ys = xs + [xs[j % R] + (1+j//R)*q for j in range(12)]
    st["classes"] += 1
    st["root_windows"] += R
    for j, x in enumerate(xs):
        ds = tuple(y-x for y in ys[j+1:j+13])
        h = gcd(*ds)
        E = ds if h == 1 else tuple(d//h for d in ds)
        C = determinant_filter(E)
        if C:
            st["passing_windows_cap57"] += 1
            if E[-1]*(E[-1]+1) <= 56*C:
                st["passing_windows_cap56"] += 1
            passed.setdefault(E, (C, q, x*x % q, x))

for q in range(1, 2049):
    classes = {}
    for x in range(1, q+1):
        if gcd(x, q) == 1:
            classes.setdefault(x*x % q, []).append(x)
    for xs in classes.values():
        harvest(q, xs, 0)
for q in range(2049, 100001):
    harvest(q, list(sqrt_mod(1, q, all_roots=True)), 1)

print("harvest statistics (all classes; then class 1):", [dict(s) for s in stats])
print("distinct determinant survivors cap 57 / cap 56:", len(passed),
      sum(E[-1]*(E[-1]+1) <= 56*rec[0] for E, rec in passed.items()))
print("survivor examples (positive offsets, (C, source q, class, first root)):",
      sorted(passed.items())[:8], flush=True)

from sympy import divisors
spans = Counter()
certs = {}
pairs = 0
for E, (C, q0, cls, x0) in passed.items():
    W = E[-1]
    # Bezout combination sum(a_e*e)=1 gives t=sum(a_e*e^2).
    # All e*(e-t) vanish mod C by the defining minors.
    h, t = E[0], E[0]**2 % C
    for e in E[1:]:
        d = gcd(h, e)
        b = pow(e//d, -1, h//d) if h//d > 1 else 0
        a = (d-b*e)//h
        h, t = d, (a*t+b*e*e) % C
        if h == 1:
            break
    assert h == 1 and all(e*(e-t) % C == 0 for e in E)
    for g in divisors(C):
        H = cap*g//W
        for v in range(1, (H-1)//W+1):
            if gcd(v, g) != 1:
                continue
            # For this divisor g the required congruence is u = -vt mod g.
            for u in range((-v*t) % g or g, H-v*W+1, g):
                if gcd(u, v) != 1:
                    continue
                actual = gcd(*(e*(u+v*e) for e in E))
                assert actual % g == 0
                if actual != g:
                    continue
                pairs += 1
                G = 4*v*g
                roots = (u,) + tuple(u+2*v*e for e in E)
                diffs = tuple(x*x-u*u for x in roots)
                assert gcd(*diffs) == G
                ix = tuple(z//G for z in diffs)
                S = ix[-1]
                spans[S] += 1
                cert = (G, u*u, roots, ix, (0,)+E, u, v)
                if S not in certs or cert < certs[S]:
                    certs[S] = cert
print("exact affine images by span:", sorted(spans.items()), "total:", pairs)
print("win certificate (G,a,roots,indices,template,u,v):",
      min((c for s,c in certs.items() if s <= 56), default=None))
print("span-57 control certificate:", certs.get(57))
```
