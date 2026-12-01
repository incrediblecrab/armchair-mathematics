```python
import json
from collections import Counter
from fractions import Fraction
from math import comb, gcd
from time import monotonic
from sympy import Poly, ZZ, symbols
from sympy.external.gmpy import MPZ, GROUND_TYPES

path = "/home/runner/work/_temp/w/dual_chow_triples_8e98iqud.jsonl"
with open(path) as f:
    rows = [json.loads(line) for line in f]
x = symbols("x")

def primitive(a):
    g = gcd(*map(int, a))
    return [MPZ(v // g) for v in a]

def variations(a):
    signs = [1 if v > 0 else -1 for v in a if v]
    return sum(i != j for i, j in zip(signs, signs[1:]))

def sturm(coeff):
    # Positive rescalings preserve Sturm variations. In the regular-degree
    # subresultant PRS the exact divisor is the previous leading coefficient squared.
    a = primitive(coeff[::-1])
    deg = len(a)-1
    b = primitive([a[j]*(deg-j) for j in range(deg)])
    chain = [a, b]
    divisor = 1
    while len(b) > 1:
        u, v = a[0], b[0]
        e = v*a[1]-u*b[1]
        uv, vv = u*v, v*v
        pad = b+[0]
        h = []
        for j in range(len(b)-1):
            z, rem = divmod(uv*pad[j+2]+e*b[j+1]-vv*a[j+2], divisor)
            assert rem == 0
            h.append(z)
        if not h[0]:
            p = Poly.from_list(coeff[::-1], gens=x, domain=ZZ).sqf_part()
            polys = p.sturm()
            heads = [s.LC() for s in polys]
            return (p.degree(), variations([(-1)**s.degree()*v for s,v in zip(polys,heads)]),
                    variations([s.TC() for s in polys]), variations(heads))
        chain.append(h)
        a, b, divisor = b, h, vv
    return (deg, variations([(-1)**(len(s)-1)*s[0] for s in chain]),
            variations([s[-1] for s in chain]), variations([s[0] for s in chain]))

def gamma(h):
    D = len(h)-1
    g = []
    for j in range(D//2+1):
        g.append(h[j]-sum(v*comb(D-2*i,j-i) for i,v in enumerate(g)))
    assert all(v > 0 for v in g)
    return g

start = monotonic()
print("Integer backend:", GROUND_TYPES, flush=True)
counts = Counter()
best = {}
anchor = (2,2,3,4,5)
for q,d,a,b,c,h in rows:
    par = (q,d,a,b,c)
    g = gamma(h)
    s,vm,v0,vp = sturm(g)
    if vm-v0 != s or v0 != vp:
        print("GAMMA DEFICIT", par, g, (s,vm,v0,vp), "H*", h, "H* Sturm", sturm(h), flush=True)
        break
    counts[q, "tests"] += 1
    counts[q, "simple full gamma degree"] += (s == (len(h)-1)//2)
    counts[q, "interior, unequal"] += (1 < d < a and a != c)
    counts[q, "interior, all distinct"] += (1 < d < a < b < c)
    for j in range(1,len(g)-1):
        ratio = Fraction(g[j]**2, g[j-1]*g[j+1])
        if q not in best or ratio < best[q][0]:
            best[q] = ratio, par, j
    if par == anchor:
        print("Anchor gamma ascending:", g, "gamma Sturm:", (s,vm,v0,vp),
              "H* Sturm:", sturm(h), flush=True)
else:
    for q in (2,3,4,5):
        val,par,j = best[q]
        print("q =", q, {k:n for (Q,k),n in counts.items() if Q == q},
              "min floor(10^6 * adjacent gamma ratio) =", 10**6*val.numerator//val.denominator,
              "at", par, "j =", j, flush=True)
    print("Gamma sweep seconds:", round(monotonic()-start,2), flush=True)
    for par in [(2,1,1,1,23),(3,4,7,9,12),(4,7,8,11,12),(5,12,12,12,12)]:
        h = next(row[-1] for row in rows if tuple(row[:-1]) == par)
        t = monotonic()
        print("Full H* Sturm:", par, sturm(h), "seconds:", round(monotonic()-t,4), flush=True)
```
