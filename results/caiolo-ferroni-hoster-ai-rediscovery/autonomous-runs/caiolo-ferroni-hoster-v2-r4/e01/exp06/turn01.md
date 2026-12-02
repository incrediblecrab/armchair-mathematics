```python
from functools import cache
from math import comb
from collections import defaultdict
import sympy as sp
from sympy.polys.rings import ring

P, s, q = ring("s,q", sp.ZZ)
one, zero = P.one, P.zero

def gaussians(p):
    g = {(0, 0): one}
    for n in range(1, 8):
        for k in range(n + 1):
            g[n, k] = g.get((n-1, k), zero) + p**(n-k)*g.get((n-1, k-1), zero)
    return g

Gs, Gq = gaussians(s), gaussians(q)
types = [(i, t) for i in range(8) for t in "IO"
         if (t == "I" and i <= 6) or (t == "O" and i >= 1)]

def upper(i, t, j, u):
    d = j-i
    if u == "I":
        return Gs.get((6-i, d), zero) if t == "I" else zero
    n = Gq[7-i, d]
    return n - Gq.get((6-i, d), zero) if t == "I" else n

# A=(zeta^rev)^sgn, B=zeta^sgn, so the dual kernel is A^{-1}B.
# Definition 2.4 gives ((B-xA)/(1-x)) H* = A.
# The matrix on the left has interval entries (-1)^d (1+x+...+x^d).
h = {}
for i, t in reversed(types):
    w = [zero]*(8-i)
    w[7-i] = (-1)**(7-i)*one
    for (j, u), arr in h.items():
        if j <= i:
            continue
        d = j-i
        n = (-1)**d * upper(i, t, j, u)
        if not n:
            continue
        for k, f in enumerate(arr):
            term = n*f
            for b in range(d+1):
                w[k+b] = w[k+b] - term
    if i < 7:
        assert not w[-1] and w[:-1] == w[:-1][::-1]
    h[i, t] = w

c = h[0, "I"][:7]
a = c[0]
b = c[1] - 6*a
f = c[2] - 15*a - 4*b
g = c[3] - 20*a - 6*b - 2*f
R = [a, b, f, g]  # descending coefficients in y = 2+x+1/x
assert all(c[k] == sum((R[j]*comb(6-2*j, k-j) for j in range(4)
                         if 0 <= k-j <= 6-2*j), zero) for k in range(7))
D = b*b*f*f - 4*a*f**3 - 4*b**3*g - 27*a*a*g*g + 18*a*b*f*g

def at(p, S, Q):
    return sum(int(z)*S**i*Q**j for (i,j),z in p.items())

assert at(a, 2, 2) == 2**21
print("s=2, q=4: R descending =", [at(p, 2, 4) for p in R],
      "discriminant =", at(D, 2, 4), flush=True)

Q = sp.Symbol("Q")
for S in (2, 3, 4, 5):
    coeff = defaultdict(int)
    for (i,j),z in D.items():
        coeff[j] += int(z)*S**i
    poly = sp.Poly.from_dict({(j,):v for j,v in coeff.items()}, Q, domain=sp.ZZ)
    roots = poly.intervals(inf=0, eps=sp.Rational(1, 64))
    print("s =", S, "nonnegative q-root isolators (multiplicities):", roots,
          "leading sign =", sp.sign(poly.LC()), flush=True)
    end = max((hi for ((lo,hi),m) in roots), default=0)
    power, e = S*S, 2
    while True:
        dval = int(poly.eval(power))
        if dval <= 0:
            print("admissible nonpositive discriminant:", S, e, power, dval,
                  [at(p, S, power) for p in R], flush=True)
        if power > end:
            break
        power *= S
        e += 1

# Test for a certificate over the entire admissible region, not just sampled powers.
# Expand p(2+u, (2+u)^2+v) in Z[u,v], shifting q and then s.
def shift(p):
    mid, out = defaultdict(int), defaultdict(int)
    for (i,j),z in p.items():
        z = int(z)
        for k in range(j+1):
            mid[i+2*(j-k), k] += z*comb(j,k)
    for (i,k),z in mid.items():
        if z:
            for l in range(i+1):
                out[l,k] += z*comb(i,l)*2**(i-l)
    return {ij:z for ij,z in out.items() if z}

for name, p in zip(("a","b","c","d","disc"), R+[D]):
    z = shift(p)
    assert sum(v*2**i*3**j for (i,j),v in z.items()) == at(p, 4, 19)
    neg = [(ij,v) for ij,v in sorted(z.items()) if v < 0]
    print(name, "shifted bidegrees =", tuple(max(ij[k] for ij in z) for k in (0,1)),
          "nonzero coefficients =", len(z), "negative =", len(neg),
          "constant =", z.get((0,0),0), "least nonzero =", min(z.values()),
          "first negative indices =", [ij for ij,v in neg[:5]], flush=True)
```
