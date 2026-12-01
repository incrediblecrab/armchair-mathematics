```python
from collections import Counter
from functools import cache
from math import comb, factorial
import sympy as s

m = s.symbols("m")
types = [(0, 0), (1, 1)] + [(n, k) for n in range(2, 8) for k in range(n + 1)]

@cache
def partitions(mask):
    if not mask:
        return ((),)
    bit = mask & -mask
    out = []
    for p in partitions(mask ^ bit):
        out.append((bit,) + p)
        for i in range(len(p)):
            out.append(p[:i] + (p[i] | bit,) + p[i+1:])
    return tuple(out)

@cache
def flat_patterns(n, k):
    # Multiplicity of the quotient type (b,j) with e free gain choices.
    out = Counter()
    marks, allbits = (1 << k) - 1, (1 << n) - 1
    for Z in range(1 << n):
        if Z.bit_count() == 1 and not (Z & marks):
            continue
        for p in partitions(allbits ^ Z):
            b = len(p)
            j = b if Z else sum(B.bit_count() > 1 or bool(B & marks) for B in p)
            out[b, j, n-Z.bit_count()-b] += 1
    return out

def compute(M):
    mu, T, H = {}, {}, {}
    for u in types:
        n, k = u
        N = Counter()
        for (b, j, e), mult in flat_patterns(n, k).items():
            N[b, j] += mult * M**e
        assert N.pop(u) == 1
        # Aggregate zeta by quotient type; invert the unitriangular matrix.
        row = Counter({u: 1})
        for v, count in N.items():
            for w, val in mu[v].items():
                row[w] -= count * val
        mu[u] = row
        W = {v: (-1)**(n-v[0]) * val for v, val in row.items()}
        assert min(W.values()) >= 0
        if n == k:
            prod = [1]
            for i in range(n):
                c = 1 + i*M
                prod = [c*a+b for a,b in zip(prod+[0], [0]+prod)]
            assert prod == [W.get((b,b), 0) for b in range(n+1)]
        # Theorem 4.1: only transitions AFTER the initial flat get a power sum.
        t = [0]*max(n,1) if n else [1]
        for v, val in W.items():
            d = n-v[0]
            if d >= 2:
                for i, a in enumerate(T[v]):
                    for j in range(1, d):
                        t[i+j] += val*a
        T[u] = t
        h = [0]*max(n,1)
        for v, val in W.items():
            for i, a in enumerate(T[v]):
                h[i] += val*a
        assert h == h[::-1]
        H[u] = h
    G = []
    for k in range(8):
        h = H[7,k]
        g = []
        for i in range(4):
            g.append(h[i] - sum(g[j]*comb(6-2*j,i-j) for j in range(i)))
        G.append(g)
    return G

# Every transition has m-degree <= rank drop. This also holds under
# triangular inversion and chain multiplication, so degree <= 7 suffices.
samples = [compute(M) for M in range(2, 12)]
def recover(ys):
    vals, expr = list(ys[:8]), 0
    for i in range(8):
        expr += vals[0]*s.prod(m-2-j for j in range(i))/factorial(i)
        vals = [b-a for a,b in zip(vals, vals[1:])]
    p = s.Poly(expr.expand(), m, domain=s.ZZ)
    assert all(p.eval(i+2)==v for i,v in enumerate(ys))
    return p

G = [[recover([a[k][j] for a in samples]) for j in range(4)] for k in range(8)]
for k in range(8):
    assert all(7*G[k][j] == (7-k)*G[0][j] + k*G[7][j] for j in range(4))
for k in (0,7):
    print("k =", k, "gamma coefficients in ascending m-powers:",
          [list(reversed(p.all_coeffs())) for p in G[k]])
for k, (d,c,b,a) in enumerate(G):
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    shifted = D.shift(2).all_coeffs()
    print("k =", k, "gamma(m=2) =", samples[0][k],
          "deg(D), sign(D(2)) =", (D.degree(), s.sign(D.eval(2))),
          "D roots in [2,infty) =", D.intervals(inf=2, eps=s.Rational(1,1000)),
          "#nonpositive coeffs D(2+m) =", sum(1 for v in shifted if v <= 0),
          "all gamma(2+m) coeffs positive =",
          all(v > 0 for p in G[k] for v in p.shift(2).all_coeffs()))
```
