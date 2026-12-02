```python
from math import comb
from time import monotonic
import sympy as sp
from sympy.polys.euclidtools import dup_discriminant

q, t = sp.symbols("q t")
Q = sp.Poly(q, q, domain=sp.ZZ)
one, zero = Q**0, 0*Q
B, F = [[one]], [[one]]

def advance(r):
    row = B[-1]
    B.append([one] + [row[i-1] + Q**i*row[i] for i in range(1,r)] + [one])
    AF = [None]
    for i in range(1,r+1):
        col = [zero]*(r+1)
        for j,c in enumerate(F[r-i]):
            v = (-1)**i*c
            for k in range(i+1):
                col[j+k] += v
        AF.append(col)
    f = [((-1)**r*one if j == r else zero) -
         sum((B[r][i]*AF[i][j] for i in range(1,r+1)), zero)
         for j in range(r+1)]
    assert f.pop().is_zero
    F.append(f)
    for s in range(r):
        h = [f[j]+sum((B[s][i]*AF[i][j] for i in range(1,s+1)), zero)
             for j in range(r)]
        assert h == h[::-1]
        g = []
        for j in range((r-1)//2+1):
            g.append(h[j]-sum((v*comb(r-1-2*i,j-i) for i,v in enumerate(g)), zero))
        yield s, g

def ev(desc, x):
    v = 0
    for a in desc:
        v = v*x + a
    return v

def disc_at(cols, u):
    return int(dup_discriminant([sp.ZZ(ev(c,u)) for c in reversed(cols)], sp.ZZ))

def exact_taylor(values):
    # Newton forward interpolation at u=0,1,..., then conversion from
    # falling factorials to powers of u. The discriminant belongs to ZZ[u].
    diffs, newton, fact = values, [], 1
    while any(diffs):
        i = len(newton)
        if i:
            fact *= i
        c, rem = divmod(diffs[0], fact)
        assert rem == 0
        newton.append(c)
        diffs = [b-a for a,b in zip(diffs,diffs[1:])]
    assert newton
    p = [newton[-1]]
    for i in range(len(newton)-2,-1,-1):
        p = [newton[i]-i*p[0]] + [a-i*b for a,b in zip(p,p[1:])] + [p[-1]]
    return p

def certify(r, s, g):
    cols = [list(map(int,p.shift(2).all_coeffs())) for p in g]
    # No root can cross 0 or escape to infinity as q varies over [2,infinity).
    assert all(min(c) >= 0 and c[-1] > 0 for c in (cols[0], cols[-1]))
    m = len(g)-1
    G2 = sp.Poly.from_list([c[-1] for c in reversed(cols)], t, domain=sp.ZZ)
    nneg = G2.count_roots(-sp.oo, 0)
    if nneg != G2.sqf_part().degree():
        print("COUNTEREXAMPLE (r,s,q)", (r,s,2), "G =", G2.as_expr(),
              "square-free degree", G2.sqf_part().degree(), "negative roots", nneg)
        raise SystemExit
    assert nneg == m
    # The degree-m discriminant is homogeneous of total degree 2m-2.
    bound = (2*m-2)*max(len(c)-1 for c in cols)
    p = exact_taylor([disc_at(cols,u) for u in range(bound+1)])
    assert ev(p[::-1],bound+1) == disc_at(cols,bound+1)
    if min(p) <= 0:
        print("INCONCLUSIVE SHIFT CERTIFICATE", (r,s), "degree", len(p)-1,
              "nonpositive coefficients", sum(a <= 0 for a in p), flush=True)
        return None
    return len(p)-1, min(p), p[-1]

start = monotonic()
for r in range(1,15):
    records = []
    for s,g in advance(r):
        if r >= 5:
            records.append(certify(r,s,g))
    if records:
        ok = [v for v in records if v is not None]
        print("rank",r,"all-q certificates",len(ok),"of",r,
              "(disc degree, min shifted coeff, leading coeff) across passes:",
              sorted(set(ok)), "elapsed seconds", int(monotonic()-start), flush=True)
    if monotonic()-start > 160:
        break
```
