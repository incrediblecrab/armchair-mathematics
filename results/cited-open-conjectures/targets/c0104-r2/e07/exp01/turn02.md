```python
import gzip
import json
import time
from collections import Counter
from math import comb, gcd
from sympy import Poly, QQ, Rational, Symbol, ZZ, ceiling, floor

gvar = Symbol("g")
start = time.monotonic()

def primitive_polynomial(c):
    # Convert n! * sum_j c[j] binom(g,j) to descending powers of g.
    n = len(c) - 1
    p = [c[n]]
    scale = 1
    for j in range(n - 1, -1, -1):
        scale *= j + 1
        p = ([p[0]] + [p[k] - j*p[k-1] for k in range(1, len(p))]
             + [scale*c[j] - j*p[-1]])
    content = gcd(*p)
    return Poly.from_list([v // content for v in p], gvar, domain=ZZ)

files = {5: "paired_r5_alss9rrs.json.gz", 6: "paired_r6_mxur08zo.json.gz"}
for r, name in files.items():
    d = comb(r, 2)
    with gzip.open(name, "rt") as f:
        data = json.load(f)
    for s in (0, 1):
        stats = Counter()
        for ss, m, u, c in data:
            if ss != s:
                continue
            # At most one permutation factor can be P_0. All other
            # factors are divisible by x, giving this forced zero prefix.
            h = 0
            while True:
                J = [k + h*(s + k//2) for k in range(r)]
                if d + sum(J) - r + int(J[0] == 0) >= m:
                    break
                h += 1
            assert len(c) == 2*(m-d) + 1
            assert c[:h] == [0]*h and c[h:] and min(c[h:]) > 0, (r,s,m,u,h)
            stats["strict-support certificates"] += 1
            stats["largest first positive gap"] = max(stats["largest first positive gap"], h)

            p = primitive_polynomial(c)
            roots = p.intervals(eps=Rational(1, 8), fast=True)
            stats["distinct real roots counted per polynomial"] += len(roots)
            stats["real roots with multiplicity"] += sum(mult for _, mult in roots)
            sign = (-1)**p.degree()  # leading coefficient is positive
            left = None
            for (lo, hi), mult in roots:
                if sign < 0:
                    stats["negative real intervals"] += 1
                    if hi > 0:
                        assert lo >= 0
                        stats["negative intervals extending above zero"] += 1
                        # The true open negative interval lies inside
                        # (left, hi), using the OUTER isolating endpoints.
                        first = 0 if left is None else max(0, int(floor(left)) + 1)
                        for g in range(first, int(ceiling(hi))):
                            v = p.eval(g)
                            stats["integer tests in enclosing intervals"] += 1
                            if v < 0:
                                print("NEGATIVE: recompute original coefficient at",
                                      (r,s,g,m,u), flush=True)
                                raise SystemExit
                sign *= (-1)**mult
                left = lo
            assert sign == 1
            if m == 3*d and u == m//2:
                positive_axis = [(str(lo), str(hi), mult)
                                 for (lo,hi),mult in roots if hi >= 0 and lo >= 0]
                print("top balanced split", (r,s,m,u), "first positive integer gap", h,
                      "nonnegative root isolators", positive_axis, flush=True)
            if stats["strict-support certificates"] % 100 == 0:
                print("progress", r,s,stats["strict-support certificates"],
                      "seconds", round(time.monotonic()-start,1), flush=True)
        print("COMPLETE", r,s,dict(stats), "seconds", round(time.monotonic()-start,1), flush=True)
```
