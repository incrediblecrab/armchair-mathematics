```python
from math import comb, gcd
from functools import reduce
from itertools import accumulate
import sympy as sp

t = sp.Symbol("t")
L = 28
grid = 1 << L

def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def scan(q, limit):
    H, row, guides = [[1]], [1], []
    powers = [q**i for i in range(limit+1)]
    mob = [q**comb(i, 2) for i in range(limit+1)]
    fallbacks = 0

    for r in range(1, limit+1):
        row = [1] + [row[j-1] + powers[j]*row[j] for j in range(1,r)] + [1]
        # Theorem 4.1 grouped by penultimate flat; each rank-j term
        # contributes row[j]*mob[r-j]*H[j]*(x+...+x^(r-j-1)).
        diff = [0]*(r+1)
        for j in range(r-1):
            b = row[j]*mob[r-j]
            for i, a in enumerate(H[j]):
                v = a*b
                diff[i+1] += v
                diff[i+r-j] -= v
        h = list(accumulate(diff[:-1]))
        h[0] += mob[r]
        assert h == h[::-1]
        H.append(h)

        m = (r-1)//2
        if not m:
            continue
        rem, g = h.copy(), []
        for k in range(m+1):
            v = rem[k]
            g.append(v)
            for i in range(r-2*k):
                rem[k+i] -= v*comb(r-1-2*k, i)
        assert not any(rem) and min(g) > 0

        # P(t) is a positive multiple of G_r(q*t). Evaluate at dyadic
        # rationals p/grid using integer Horner on grid^m*P(p/grid).
        a = [v*powers[k] for k, v in enumerate(g)]
        content = reduce(gcd, a)
        a = [v//content for v in a]
        c = [v << (L*(m-k)) for k, v in reversed(list(enumerate(a)))]
        def sign(p):
            y = c[0]
            for v in c[1:]:
                y = y*p + v
            return (y > 0) - (y < 0)

        left = min(-grid, 2*min(guides, default=-grid))
        while sign(left) != (-1)**m:
            left *= 2
        pts = [(left, (-1)**m)]
        for p in guides:
            z = sign(p)
            if z and left < p < 0:
                pts.append((p,z))
        pts.append((0,1))
        brackets = [(p,v,b) for (p,b),(v,e) in zip(pts,pts[1:]) if b != e]

        if len(brackets) == m:
            # m disjoint sign changes already certify m simple negative roots.
            guides = []
            for lo, hi, slo in brackets:
                while hi-lo > 1:
                    mid = (lo+hi)//2
                    z = sign(mid)
                    if z == 0:
                        lo = hi = mid
                    elif z == slo:
                        lo = mid
                    else:
                        hi = mid
                guides.append((lo+hi)//2)
        else:
            fallbacks += 1
            P = sp.Poly.from_list(a[::-1], t, domain=sp.ZZ)
            roots = P.intervals(sup=0, eps=sp.Rational(1,16*grid))
            if len(roots) != m:
                S = P.sqf_part()
                chain = S.to_field().sturm()
                vm = variations([sp.sign(f.LC())*(-1)**f.degree() for f in chain])
                vz = variations([sp.sign(f.TC()) for f in chain])
                vp = variations([sp.sign(f.LC()) for f in chain])
                print("exception q,r =", (q,r), "sqf degree =", S.degree(),
                      "Sturm (-inf,0,+inf) =", (vm,vz,vp),
                      "G ascending =", g, flush=True)
                if vm-vz != S.degree():
                    return False
            guides = [int(grid*(lo+hi)/2) for (lo,hi),mult in roots]
        if r in (50, 80, 110, 140, limit):
            print("q =", q, "all ranks through", r, "pass;",
                  "negative roots at this rank:", m,
                  "exact isolation fallbacks so far:", fallbacks, flush=True)
    return True

for q, limit in [(2,160), (3,110), (4,100), (5,90), (7,80), (8,80), (9,80)]:
    if not scan(q, limit):
        break
```
