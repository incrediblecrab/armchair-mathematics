```python
from collections import defaultdict
import sympy as sp
from sympy.polys.rings import ring

def gaussians(t):
    rows = [[1]]
    for n in range(1, 6):
        p = rows[-1]
        rows.append([1] + [p[k-1] + t**k*p[k] for k in range(1, n)] + [1])
    return rows

def chow(s, q):
    gs, gq = gaussians(s), gaussians(q)
    ranks = list(range(6)) + list(range(1, 7))  # I_0,...,I_5,A_0,...,A_5
    H = [None]*12
    for i in reversed(range(12)):
        dtop = 6 - ranks[i]
        h = [(-1)**dtop if k == dtop else 0 for k in range(3)]
        for j in range(i+1, 12):
            if j < 6:
                z = gs[5-i][j-i]
            elif i >= 6:
                z = gq[11-i][j-i]
            else:
                k = j-6
                if k < i:
                    continue
                z = q**(5-k)*gq[5-i][k-i]
            d = ranks[j] - ranks[i]
            # T H* = V, where V=(zeta^rev)^sgn and
            # T=V(-bar(kappa_dual)) has interval entry (-1)^d(1+x+...+x^d).
            for k in range(3):
                h[k] -= (-1)**d*z*sum(H[j][k-e] for e in range(min(k, d)+1))
        H[i] = h
    a, h1, h2 = H[0]
    b = h1-5*a
    c = h2-10*a-3*b
    return a, h1, h2, b, c, b*b-4*a*c

R, u, v = ring("u,v", sp.ZZ)
a, h1, h2, b, c, D = chow(u, v)
for name, P in zip(("gamma0", "gamma1", "gamma2", "D"), (a, b, c, D)):
    jmax = max(j for i, j in P)
    print(name, "bidegrees", (max(i for i, j in P), jmax),
          "leading coefficient in q", sorted((i, int(n)) for (i,j), n in P.items() if j == jmax))

# A coefficientwise certificate on the whole admissible region, if it succeeds.
shifted = chow(2+u, (2+u)**2+v)
for name, P in zip(("gamma0", "gamma1", "gamma2", "D"), (shifted[0], *shifted[3:])):
    neg = [(ij, int(n)) for ij, n in P.items() if n < 0]
    print("s=2+u, q=s^2+v:", name, "terms", len(P), "negative", len(neg),
          "constant", int(P.get((0,0), 0)), "first negatives", sorted(neg)[:3])

Q = sp.Symbol("Q")
def fixed_s(s):
    coeff = defaultdict(int)
    for (i,j), n in D.items():
        coeff[j] += int(n)*s**i
    return sp.Poly.from_dict({(j,): n for j,n in coeff.items()}, (Q,), domain=sp.ZZ)

for s in (2, 3, 4, 5, 8, 16, 64):
    p = fixed_s(s)
    intervals = p.intervals(inf=1, eps=sp.Rational(1, 64))
    print("s", s, "all root brackets for q>=1 (with multiplicity)", intervals,
          "sign at +infinity", sp.sign(p.LC()))

field_sizes = sorted({int(p)**e for p in sp.primerange(2, 257)
                      for e in range(1, 9) if int(p)**e <= 256})
tested = 0
hits = []
for s in field_sizes:
    p = fixed_s(s)
    for m in range(2, 17):
        tested += 1
        if p.eval(s**m) < 0:
            hits.append((s, m))
print("power tests", tested, "negative count", len(hits))
for s, m in [(2, 2), (2, 3), (3, 2)] + hits[:3]:
    result = chow(s, s**m)
    assert result[-1] == fixed_s(s).eval(s**m)
    print("(s,m,h0,h1,h2,D)", (s, m, *result[:3], result[-1]))
```
