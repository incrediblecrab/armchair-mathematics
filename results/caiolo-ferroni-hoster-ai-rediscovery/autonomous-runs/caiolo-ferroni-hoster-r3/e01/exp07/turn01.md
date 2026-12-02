```python
from functools import cache
from math import comb, factorial
from collections import Counter
import sympy as sp

# Return the four gamma coefficients in the basis binom(n,j).
def flag_gamma(q):
    @cache
    def G(a, i):
        if i < 0 or i > a:
            return 0
        if i == 0 or i == a:
            return 1
        return G(a-1, i-1) + q**i * G(a-1, i)

    @cache
    def below(a, b, mask):
        if not mask:
            return 1
        r = mask.bit_length()
        rest = mask ^ (1 << (r-1))
        return sum(G(a, r-j)*comb(b, j)*below(r-j, j, rest)
                   for j in range(max(0, r-a), min(r, b)+1))

    h = [[0]*7 for _ in range(64)]
    h[0][0] = 1
    for mask in range(1, 64):
        r = mask.bit_length()
        rest = mask ^ (1 << (r-1))
        for j in range(r+1):
            h[mask][j] = G(7, r-j)*below(r-j, j, rest)
    for i in range(6):
        for mask in range(64):
            if mask & (1 << i):
                h[mask] = [u-v for u,v in zip(h[mask], h[mask ^ (1 << i)])]
    g = [[0]*7 for _ in range(4)]
    for s in range(32):
        if not s & (s << 1):
            k = s.bit_count()
            g[k] = [u+v for u,v in zip(g[k], h[63 ^ s])]
    e = [1]+[0]*6
    for k in range(1,7):
        for j in range(k,0,-1):
            e[j] += q**k * e[j-1]
    assert g[0] == e[::-1]
    return g

def gamma_at(g, n):
    return [sum(c*comb(n,j) for j,c in enumerate(row)) for row in g]

def disc(gamma):
    d,c,b,a = gamma
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

# 24! times the standard-monomial coefficient vector, from values at n=0,...,24.
def monomial(diffs):
    p = [0]*25
    fall = [1]
    for j,d in enumerate(diffs):
        scale = d * (factorial(24)//factorial(j))
        for i,c in enumerate(fall):
            p[i] += scale*c
        fall = [a-j*b for a,b in zip([0]+fall, fall+[0])]
    return p

def signstats(vals):
    return dict(Counter((v>0)-(v<0) for v in vals))

X = sp.Symbol("n")
qs = sorted(set(range(2,88)) | {97, 101, 127, 256, 1024, 65537, 2**32})
records = {}
isolated = []
hit = None
for q in qs:
    g = flag_gamma(q)
    ds = [disc(gamma_at(g,n)) for n in range(25)]
    dn = differences(ds)
    p = monomial(dn)
    records[q] = (dn, p)
    if q in (2,3):
        print("q =", q, "gamma(n=0) =", gamma_at(g,0),
              "gamma(n=q) =", gamma_at(g,q), "Delta(n=q) =", disc(gamma_at(g,q)))
    if q == 2:
        print("q=2 gamma rows in binomial basis:", g)
    if min(p) < 0 and len(sp.factorint(q)) == 1:
        P = sp.Poly.from_list(p[::-1], X).primitive()[1]
        roots = P.intervals(inf=0, eps=sp.Rational(1,8))
        if roots:
            isolated.append((q,roots))
        ns = {0, 1}
        for (lo,hi),mult in roots:
            ns.update(range(max(0,int(lo)-2), int(hi)+4))
        for n in sorted(ns):
            gam = gamma_at(g,n)
            if disc(gam) < 0:
                hit = (q,n,gam,disc(gam))
                break
    if hit:
        break
print("positive-axis isolations with roots:", isolated[:12], "number of q:", len(isolated))
print("counterexample:", hit)
if not hit:
    # Each flag has q-degree <= binom(7,2): refining the chain of old
    # subspaces to a complete flag only increases its q-degree.
    # Hence Delta has q-degree <= 84. Use the 86th row to check this bound.
    for typ, name in [(0,"binomial(n,j)"),(1,"n^j scaled by 24!")]:
        coeff = [differences([records[q][typ][j] for q in range(2,88)])
                 for j in range(25)]
        assert all(row[85] == 0 for row in coeff)
        neg = [(j,i) for j,row in enumerate(coeff) for i,v in enumerate(row[:85]) if v<0]
        print(name, "mixed coefficient signs:", signstats(v for row in coeff for v in row[:85]),
              "negative indices (n,q) prefix:", neg[:40])
        print("nonzero q-degrees by n-column:", [max((i for i,v in enumerate(row) if v),default=-1) for row in coeff])
    print("sampled q with negative standard coefficients:",
          [q for q in qs if min(records[q][1]) < 0])
```
