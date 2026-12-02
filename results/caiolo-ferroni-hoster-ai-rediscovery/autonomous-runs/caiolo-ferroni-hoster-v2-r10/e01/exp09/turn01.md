```python
from functools import cache
from fractions import Fraction
from sympy import ZZ, Poly, Rational, symbols
from sympy.polys.rings import ring

R, q, s = ring("q,s", ZZ)

@cache
def gaussian(n, k, v):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    z = (q, s)[v]
    return gaussian(n-1, k-1, v) + z**k * gaussian(n-1, k, v)

@cache
def flags(c, d, mask):
    if mask == 0:
        return R.one
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    return sum((gaussian(c, a, 0) * gaussian(d, r-a, 1) * flags(a, r-a, rest)
                for a in range(max(0, r-d), min(c, r)+1)), R.zero)

beta = [flags(4, 4, m) for m in range(64)]
for j in range(6):
    for m in range(64):
        if m & (1 << j):
            beta[m] -= beta[m ^ (1 << j)]

g = [R.zero for _ in range(4)]
for m in range(32):  # stable subsets of ranks 1,...,5; complement in ranks 1,...,6
    if not (m & (m << 1)):
        g[m.bit_count()] += beta[63 ^ m]

def ev(P, Q, S):
    return sum((c * Q**i * S**j for (i,j), c in P.items()), 0)

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def stats(P):
    return (P.degrees(), len(P), sum(c < 0 for c in P.values()),
            min(P.values()), P.get((0,0), 0))

D = disc(g)
assert all(P == ev(P, s, q) for P in g)
print("G coefficient stats (bidegree, terms, negative terms, min nonzero, constant):")
print([stats(P) for P in g])
for Q,S in [(2,2), (2,3), (2,256), (256,256)]:
    G = [int(ev(P,Q,S)) for P in g]
    print((Q,S), "gamma ascending", G, "discriminant", disc(G))
print("discriminant unshifted:", stats(D))

shifts = {}
for name, Q, S in [("quadrant",q+2,s+2), ("ordered wedge",q+2,q+s+2)]:
    gg = [ev(P,Q,S) for P in g]
    shifts[name] = gg
    DD = disc(gg)
    print(name, "shifted discriminant:", stats(DD))
    print(name, "shifted gamma stats:", [stats(P) for P in gg])

# Look for parameter-independent rational separators of the three negative roots.
# At -a/b form b^3 G(-a/b), testing the signs of its shifted coefficients.
gg = shifts["ordered wedge"]
support = set().union(*(P.keys() for P in gg))
positives, negatives = [], []
for f in sorted({Fraction(i,j) for i in range(1,49) for j in range(1,49)}):
    a,b = f.numerator, f.denominator
    w = [b**3, -a*b*b, a*a*b, -a**3]
    coeff = [sum(w[k]*gg[k].get(m,0) for k in range(4)) for m in support]
    c0 = sum(w[k]*gg[k].get((0,0),0) for k in range(4))
    if min(coeff) >= 0 and c0 > 0:
        positives.append(f)
    if max(coeff) <= 0 and c0 < 0:
        negatives.append(f)
pairs = [(p,n) for p in positives for n in negatives if p > n]
if pairs:
    p,n = min(pairs, key=lambda pair: sum(f.numerator+f.denominator for f in pair))
    print("uniform separators G(-p)>0>G(-n):", p,n)
    for f in (p,n):
        a,b = f.numerator,f.denominator
        print("separator stats:", stats(sum(((-a)**k*b**(3-k)*gg[k]
                                             for k in range(4)),R.zero)))

# Isolate any discriminant zeros on the admissible half-line for fixed q.
z = symbols("z")
for Q in [2,3,4,5,7,8,9,16,64,256]:
    coeff = {}
    for (i,j), c in D.items():
        coeff[j] = coeff.get(j,0) + int(c)*Q**i
    P = Poly.from_dict({(j,):v for j,v in coeff.items()}, z, domain=ZZ)
    print("fixed q",Q,"sign at s=2",int(P.eval(2)>0) if isinstance(P.eval(2)>0,bool)
          else (1 if P.eval(2)>0 else -1 if P.eval(2)<0 else 0),
          "isolating intervals for s>=2",P.intervals(inf=2,eps=Rational(1,100)))
```
