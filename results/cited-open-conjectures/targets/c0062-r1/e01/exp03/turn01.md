```python
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
from sympy import Poly, Symbol, ZZ

t = Symbol("t")
x = Poly(t, t, domain=ZZ)
one = x**0
T = 8192  # Greater than every binom(n,d) used below.

def hhl(lam):
    # French diagram: row 0 is the bottom (longest) row.
    cells = [(r, c) for r, w in enumerate(lam) for c in range(w)]
    idx = {u: j for j, u in enumerate(cells)}
    attacks = [[j for j, (s, b) in enumerate(cells)
                if (r == s and c < b) or (r == s+1 and c > b)]
               for r, c in cells]
    arm = [lam[r]-1-c for r, c in cells]
    leg1 = [1+sum(w > c for w in lam[r+1:]) for r, c in cells]
    below = [idx.get((r-1, c)) for r, c in cells]
    np = sum(comb(w, 2) for w in lam)
    hist = [{} for _ in range(5)]
    for d in range(5):
        for chosen in combinations(range(len(cells)), d):
            S = set(chosen)
            desc = [j for j in S if below[j] is not None and below[j] not in S]
            inv = sum(b not in S for j in S for b in attacks[j]) - sum(arm[j] for j in desc)
            assert 0 <= inv <= np
            key = (np-inv, sum(leg1[j] for j in desc))
            hist[d][key] = hist[d].get(key, 0) + 1
        assert sum(hist[d].values()) == comb(len(cells), d) < T
    return hist

def branching(lam, k):
    # Independently evaluate J_{lam'}(a,b)[(1+z)/(1-b)] at a=T, b=T^k.
    a, b = T, T**k
    rho = tuple(sum(w > c for w in lam) for c in range(lam[0]))

    @cache
    def hooks(s):
        C, B = 1, {}
        for r, w in enumerate(s):
            for c in range(w):
                arm, leg = w-1-c, sum(v > c for v in s[r+1:])
                num = 1-a**arm*b**(leg+1)
                C *= num
                B[r, c] = Fraction(num, 1-a**(arm+1)*b**leg)
        return C, B

    @cache
    def g(s, d):
        if not d:
            return b**sum(r*w for r, w in enumerate(s))
        C, B = hooks(s)
        total = Fraction(0)
        for h in product(*(range(1+min(d, w-v)) for w, v in zip(s, s[1:]+(0,)))):
            m = sum(h)
            if not 1 <= m <= d:
                continue
            rows = {r for r, v in enumerate(h) if v}
            cols = {c for r in rows for c in range(s[r]-h[r], s[r])}
            nu = tuple(w-v for w, v in zip(s, h) if w > v)
            Cnu, Bnu = hooks(nu)
            weight = Fraction(C, Cnu)
            for u, bu in Bnu.items():
                if u[0] in rows and u[1] not in cols:
                    weight *= bu/B[u]
            total += weight*b**(d-m)*g(nu, d-m)
        return total/(1-b**d)

    return [g(rho, d) for d in range(5)]

@cache
def gaussian(n, r):
    if r == 0 or r == n:
        return one
    return gaussian(n-1, r-1) + x**r*gaussian(n-1, r)

@cache
def fac(n):
    return one if n == 0 else fac(n-1)*Poly.from_list([1]*n, t, domain=ZZ)

for lam in [(6,4,3,2,1), (8,6,4,2,1)]:
    n, np = sum(lam), sum(comb(w, 2) for w in lam)
    hist = hhl(lam)
    for k in (2, 3):
        packed = branching(lam, k)
        B = []
        print("lambda =", lam, "k =", k)
        for d, H in enumerate(hist):
            coeff = {}
            for (u, v), count in H.items():
                e = (k*u+v,)
                coeff[e] = coeff.get(e, 0) + count
            G = Poly.from_dict(coeff, t, domain=ZZ)
            assert int(G.eval(T)) == packed[d]
            # B_i = (1-t)^n A_i / ((t;t)_i (t;t)_{n-2i}).
            B.append(G - sum((B[j]*gaussian(n-2*j, d-j) for j in range(d)), one*0))
            A = B[d].exquo((one-x)**d)*fac(d)*fac(n-2*d)
            if d == 0:
                assert A == x**(k*np)*fac(n)
                print("  pure column verified: t^%d [ %d ]_t!" % (k*np, n))
            if d >= 2:
                p = {e: int(c) for (e,), c in A.terms()}
                lo, hi = min(p), max(p)
                neg = [(e, p[e]) for e in sorted(p) if p[e] < 0]
                print("  i =", d, "support bounds =", (lo, hi),
                      "gaps =", hi-lo+1-len(p), "end coefficients =", (p[lo], p[hi]),
                      "min on interval =", min(p.get(e, 0) for e in range(lo, hi+1)),
                      "negative count =", len(neg), "first negative =", neg[:1])
```
