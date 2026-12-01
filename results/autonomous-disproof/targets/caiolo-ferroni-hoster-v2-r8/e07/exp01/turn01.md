```python
from math import comb, frexp, ldexp, sqrt
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

N = 60
W = 384
X = 1 << W
mask = X - 1
choose = [[comb(i, j) for j in range(i + 1)] for i in range(N + 1)]

def compute(k):
    # A state is a complement with a elements inside the hyperplane, b outside.
    def rank(a, b):
        return min(k, min(a, k - 1) + b)
    rows = [[] for _ in range(N + 1)]
    gamma = {}
    for a in range(N + 1):
        for b in range(N - a + 1):
            t = rank(a, b)
            if (a and rank(a - 1, b) < t) or (b and rank(a, b - 1) < t):
                continue
            r = a + b - t
            if r == 0:
                assert a == b == 0
                h = 1
            else:
                buckets = [0] * r
                for i in range(a + 1):
                    ai = choose[a][i]
                    for j, u, v in rows[i]:
                        if j > b:
                            break
                        buckets[u] += (ai * choose[b][j]) * v
                hnum = (-1 if r % 2 else 1) * ((X - 1) << (W * r))
                for u, v in enumerate(buckets):
                    d = r - u
                    term = (v << (W * (d + 1))) - v
                    hnum += term if d % 2 else -term
                h, rem = divmod(hnum, X - 1)
                assert rem == 0 and h > 0
            rows[a].append((b, r, h))
            if r:
                # Coefficients fit: Thm 4.9 bounds H*(1) by 2^r times
                # the number of maximal chains, which is at most 60!.
                hs = [(h >> (W * j)) & mask for j in range(r)]
                assert h >> (W * r) == 0 and hs == hs[::-1]
                gs = []
                for j in range((r - 1) // 2 + 1):
                    gs.append(hs[j] - sum(g * comb(r - 1 - 2*i, j - i)
                                          for i, g in enumerate(gs)))
                assert min(gs) >= 0
                gamma[a, b] = tuple(gs)
    return gamma

def dyadic(v):
    _, e = frexp(abs(v))
    return Fraction(round(ldexp(v, 18 - e))) * Fraction(2)**(e - 18)

def signat(p, t):
    a, b = t.as_integer_ratio()
    val, den = p[-1], 1
    for c in reversed(p[:-1]):
        den *= b
        val = val*a + c*den
    return (val > 0) - (val < 0)

def guides(p):
    rr = np.roots([float(v) for v in reversed(p)])
    if any(v.real >= 0 or abs(v.imag) > abs(v.real)*1e-6 for v in rr):
        return None
    return sorted(v.real for v in rr)

def cuts_for(polys):
    roots = [guides(p) for p in polys]
    if any(r is None for r in roots):
        return None
    cuts = []
    for j in range(len(roots[0]) - 1):
        l, u = max(r[j] for r in roots), min(r[j+1] for r in roots)
        if l >= u:
            return None
        cuts.append(dyadic(-sqrt(l*u)))
    return cuts

def passes(p, cuts):
    d = len(p) - 1
    return (cuts is not None and len(cuts) == d-1 and p[-1] > 0 and p[0] > 0
            and all(signat(p, t) == (-1)**(d-1-j) for j, t in enumerate(cuts)))

z = sp.Symbol("z")
for k in (4, 5, 6):
    G = compute(k)
    cases = {4: [(17,5), (26,6), (50,8)], 5: [(23,7)], 6: [(24,8)]}[k]
    for n, s in cases:
        g0, g1 = G[0,n], G[s,n-s]
        B, rem = divmod(comb(n,k-1), comb(s,k-1))
        assert not rem
        delta = [y-x for x,y in zip(g0,g1)]
        def design(b):
            return [x+b*y for x,y in zip(g0,delta)]
        end = design(B)
        cuts = cuts_for([g0, end])
        shared = passes(g0,cuts) and passes(end,cuts)
        bad = []
        fallback = 0
        for b in range(B+1):
            p = design(b)
            if passes(p, cuts if shared else cuts_for([p])):
                continue
            fallback += 1
            P = sp.Poly.from_list(p[::-1], z)
            iv = P.intervals(sup=0)
            if sum(m for _,m in iv) != P.degree() or P.eval(0) == 0:
                bad.append((b,p,iv))
        print("design (k,n,s,B,d), shared cuts, fallback count, failures:",
              (k,n,s,B,len(g0)-1), shared, fallback, bad[:1], flush=True)
        if (k,n) in ((4,17),(5,23),(6,24)):
            print("full design gamma", end, flush=True)
        if (k,n) == (4,17) and shared:
            print("rational gap cuts", [str(v) for v in cuts], flush=True)
    stats = Counter()
    first = {}
    for n in range(k+4, N+1):
        g0 = G[0,n]
        assert g0 == G[k-1,n-k+1] and g0[0] == comb(n-1,k)
        for s in range(k-1,n-1):
            g1 = G[s,n-s]
            assert g1[0] == g0[0]-comb(s,k)
            A, D = comb(n,k-1),comb(s,k-1)
            p = [D*x+A*(y-x) for x,y in zip(g0,g1)]
            tag = "mixed" if min(p)<0<max(p) else ("nonpositive" if max(p)<=0 else "nonnegative")
            stats[tag] += 1
            first.setdefault(tag,(n,s,p,D))
    print("normalized T (positive scaling), coloopless range", k, dict(stats),
          "first by sign type", first, flush=True)
```
