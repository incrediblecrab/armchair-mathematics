```python
from itertools import combinations
from math import gcd, isqrt, comb
from collections import Counter
from functools import lru_cache
from sympy import divisors

# Extend the same five-offset determinant search from W=32 to W=512.
# A gcd from any subset of the determinants is an upper bound for C.
@lru_cache(None)
def divs(n):
    return tuple(map(int, divisors(n)))

def images(F, C):
    W = F[-1]
    h, t = F[0], F[0]**2 % C
    for e in F[1:]:
        d = gcd(h, e)
        b = pow(e//d, -1, h//d) if h//d > 1 else 0
        a = (d-b*e)//h
        h, t = d, (a*t+b*e*e) % C
        if h == 1:
            break
    assert h == 1 and all(e*(e-t) % C == 0 for e in F)
    # g divides C, and g divides every e(u+ve) iff g divides u+vt.
    for g in divs(C):
        H = 18*g//W
        for v in range(1, (H-1)//W+1):
            if gcd(v, g) != 1:
                continue
            for u in range((-v*t) % g or g, H-v*W+1, g):
                if gcd(u, v) != 1 or gcd(*(e*(u+v*e) for e in F)) != g:
                    continue
                G = 4*v*g
                S = W*(u+v*W)//g
                assert S <= 18 and G*S == (u+2*v*W)**2-u*u
                yield u, v, G, S

def is_square(n):
    return n >= 0 and isqrt(n)**2 == n

counts = [Counter(), Counter()]
scores = [Counter(), Counter()]
primitive_at_width = {}
max_width = (0, None)
max_primitive_G = (0, None)
top = 0
top_roots = set()
best_fine = (0, None)
win = None
for W in range(4, 513):
    bucket = int(W > 32)
    cnt = counts[bucket]
    primitive_at_width[W] = comb(W-1, 3) - sum(
        primitive_at_width.get(W//d, 0) for d in divs(W) if d > 1)
    cnt["primitive_templates_covered"] += primitive_at_width[W]
    need = (W*(W+1)+17)//18
    D = [i*W*(W-i) for i in range(W)]
    for e in range(1, W-2):
        for f in range(e+1, W-1):
            pre = gcd(D[e], D[f], e*f*(f-e))
            if pre < need:
                continue
            h = gcd(W, e, f)
            for l in range(f+1, W):
                if gcd(h, l) != 1:
                    continue
                C = gcd(pre, D[l], e*l*(l-e), f*l*(l-f))
                if C < need:
                    continue
                F = (e, f, l, W)
                cnt["determinant_survivors"] += 1
                found = False
                for u, v, G, S in images(F, C):
                    found = True
                    cnt["images"] += 1
                    rec = ((0,)+F, C, u, v, G, S)
                    if W > max_width[0]:
                        max_width = (W, rec)
                    prim_G = G//gcd(u, 2*v)**2
                    if prim_G > max_primitive_G[0]:
                        max_primitive_G = (prim_G, rec)
                    for k in range(1, 18//S+1):
                        cnt["pairs_k="+str(k)] += 1
                        A, q, lo = (k*u)**2, k*G, k*S-56
                        hits = [j for j in range(lo, 57) if is_square(A+j*q)]
                        for start in range(lo, 1):
                            ix = tuple(j-start for j in hits if start <= j <= start+56)
                            m = len(ix)
                            scores[bucket][m] += 1
                            if m >= top:
                                if m > top:
                                    top, top_roots = m, set()
                                roots = tuple(isqrt(A+(start+i)*q) for i in ix)
                                d = gcd(*roots)
                                top_roots.add(tuple(x//d for x in roots))
                            if k > 1 and m > best_fine[0]:
                                best_fine = (m, (q, A+start*q, ix, rec, k))
                            if m >= 13 and win is None:
                                win = (57, q, A+start*q, ix, rec, k)
                cnt["templates_with_images"] += int(found)

print("W<=32 / 33<=W<=512:", [dict(c) for c in counts])
print("window square-count histograms:", [sorted(s.items()) for s in scores])
print("widest viable template; largest primitive gcd:", max_width, max_primitive_G)
print("maximum, distinct normalized root tuples at maximum:", top, len(top_roots))
print("first three maximizing root tuples:", sorted(top_roots)[:3])
print("best finer step:", best_fine, "win:", win)
```
