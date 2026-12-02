```python
from itertools import combinations
from math import comb, prod
from fractions import Fraction
from sympy import ZZ
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
# By symmetry assume 2 <= q <= s. A positive constant and no negative
# coefficients in these coordinates certify positivity on the whole wedge.
Q, S = 2 + u, 2 + u + v

def gaussians(d, z):
    rows = [[1]]
    for n in range(1, d + 1):
        p = rows[-1]
        rows.append([1] + [p[k-1] + z**k * p[k] for k in range(1, n)] + [1])
    return rows

def gamma(d, q, s):
    G, J = gaussians(d, q), gaussians(d, s)
    proper = [(e,a,b) for e in range(2) for a in range(d+1)
              for b in range(d+1) if 1 <= e+a+b <= 6
              and not (d == 3 and (e,a,b) == (1,0,0))]
    top = (1,d,d)
    flags = {}
    for t in sorted(proper, key=sum) + [top]:
        e,a,b = t
        r = 7 if t == top else sum(t)
        f = [1] + [0] * ((1 << (r-1)) - 1)
        for (h,i,j), lower in flags.items():
            k = h+i+j
            if k >= r or h > e or i > a or j > b:
                continue
            n = G[a][i] * J[b][j]
            if h < e:
                n *= q**i * s**j
            bit = 1 << (k-1)
            for mask, count in enumerate(lower):
                f[bit | mask] += n * count
        flags[t] = f

    beta = flags[top][:]
    for k in range(6):
        bit = 1 << k
        for m in range(64):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [0]*4
    for m in range(32):
        if not (m & (m << 1)):
            g[m.bit_count()] += beta[63 ^ m]
    return g

def discriminant(g):
    a,b,c,d = g  # ascending powers
    return b*b*c*c - 4*a*c**3 - 4*b**3*d + 18*a*b*c*d - 27*a*a*d*d

def ev(p, q, s):
    return sum(int(c)*(q-2)**i*(s-q)**j for (i,j),c in p.items())

def summary(p):
    co = list(p.values())
    neg = [(i,j,int(c)) for (i,j),c in p.items() if c < 0]
    return (len(co), len(neg), int(p.get((0,0),0)), int(min(co)),
            sorted(neg, key=lambda a:(a[0]+a[1],a[0]))[:2])

for d in (3,4):
    name = "shared-point deletion" if d == 3 else "rank-7 truncation"
    g = gamma(d, Q, S)
    if d == 3:
        assert g[0] == Q**6*S**6 - Q**3*S**3
    else:
        roots = [z**j for z in (Q,S) for j in range(1,5)]
        assert g[0] == sum(prod(t) for t in combinations(roots,6))
    D = discriminant(g)
    print(name, "in q=2+u, s=2+u+v")
    print("poly: (#terms, #negative, constant, min nonzero coeff, first negatives)")
    for k,p in enumerate(g):
        print("gamma", k, summary(p))
    print("discriminant", summary(D))
    print("sum of discriminant coefficients", sum(D.values()))

    fields = ([2,3,4,5,7,8,9,11,13,16,19,23,25,27,31,32,49,64]
              if d == 3 else [2**k for k in range(1,17)])
    pairs = {(q,s) for q in fields for s in fields if q <= s}
    pairs.update((q,q**k) for q in fields[:8] for k in (2,3,4,8,16,32))
    bad = []
    smallest = None
    for q,s in sorted(pairs, key=lambda p:(p[1],p[0])):
        gg = [ev(p,q,s) for p in g]
        dd = discriminant(gg)
        assert min(gg) > 0
        ratio = Fraction(dd, (gg[1]*gg[2])**2)
        if smallest is None or ratio < smallest[0]:
            smallest = (ratio,q,s)
        if dd <= 0:
            bad.append((q,s,gg,dd))
        if (q,s) in ((2,2),(2,4),(4,16)):
            assert gg == gamma(d,q,s) and dd == ev(D,q,s)
            print("sample", (q,s), "gamma", gg, "disc", dd)
    print("field pairs", len(pairs), "nonpositive discriminants", len(bad),
          "first", bad[:1])
    print("min disc/(gamma1*gamma2)^2 at", smallest[1:],
          "approx", float(smallest[0]), flush=True)
```
