```python
from functools import cache
import sympy as sp
from sympy.polys.rings import ring

R, s, q = ring("s,q", sp.ZZ)
types = [("I", i) for i in range(6)] + [("O", j) for j in range(1, 7)]

def gaussians(t):
    @cache
    def G(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return G(n-1, k-1) + t**k * G(n-1, k)
    return G

Gs, Gq = gaussians(s), gaussians(q)

def Z(a, b):
    A, i = a
    B, j = b
    if A == B == "I":
        return Gs(5-i, j-i)
    if A == B == "O":
        return Gq(6-i, j-i)
    if A == "I" and B == "O" and j > i:
        return q**(6-j) * Gq(5-i, j-1-i)
    return 0

# Propositions 4.6-4.7: A H* = B, where the per-flat entries at
# jump d are (-1)^d (1+x+...+x^d) for A and (-x)^d for B.
H = {}
for a in reversed(types):
    D = 6 - a[1]
    h = [R((-1)**D if k == D else 0) for k in range(3)]
    for b, hb in H.items():
        d = b[1] - a[1]
        if d <= 0:
            continue
        z = Z(a, b)
        if z:
            for k in range(3):
                h[k] -= (-1)**d * z * sum(hb[k-l] for l in range(min(k,d)+1))
    H[a] = h

h0, h1, h2 = H["I", 0]
g = (h0, h1-5*h0, h2-3*h1+5*h0)
disc = g[1]**2 - 4*g[0]*g[2]

def at(p, S, Q):
    return sum(c*S**i*Q**j for (i,j), c in p.items())

print("gamma bidegrees, term counts:", [(p.degree(s), p.degree(q), len(p)) for p in g])
print("discriminant bidegrees, term count:", disc.degree(s), disc.degree(q), len(disc))
for S, m in [(2,2), (2,3), (3,2)]:
    Q = S**m
    print("sample s,m,q:", S,m,Q, "gamma:", tuple(at(p,S,Q) for p in g),
          "D:", at(disc,S,Q))

# A coefficientwise certificate, if successful, rules out every extension
# exponent at once, not just the finitely many powers in a scan.
def compose(p, S, Q):
    us = [S**i for i in range(p.degree(s)+1)]
    vs = [Q**j for j in range(p.degree(q)+1)]
    return sum(c*us[i]*vs[j] for (i,j),c in p.items())

for e in (1, 2):
    shifted = compose(disc, 2+s, (2+s)**e+q)
    neg = [(ij,c) for ij,c in shifted.items() if c < 0]
    print("shift s=2+u, q=s^%s+v:" % e, "terms", len(shifted),
          "negative coefficients", len(neg), "minimum", min(shifted.values()),
          "constant", shifted.get((0,0),0), "first negatives", sorted(neg)[:3])

X = sp.Symbol("Q")
for S in (2,3,4,5,7,8,9,11,16,25,32,49):
    coeff = {}
    for (i,j),c in disc.items():
        coeff[j,] = coeff.get((j,),0) + c*S**i
    P = sp.Poly.from_dict(coeff, X, domain=sp.ZZ)
    boxes = P.intervals(inf=2, eps=sp.Rational(1,64))
    bad = [m for m in range(2,31) if P.eval(S**m) < 0]
    print("s", S, "isolators for every root q>=2 (with multiplicity)", boxes,
          "leading sign", sp.sign(P.LC()), "negative at exponents 2..30:", bad)
    if bad:
        Q = S**bad[0]
        print("CANDIDATE", S, Q, tuple(at(p,S,Q) for p in g), at(disc,S,Q))
```
