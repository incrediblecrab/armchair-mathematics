```python
from collections import Counter
from itertools import product
from math import comb, gcd
import sympy as S

t = S.symbols("t")
types = [
    ("id", (1, 1, 1), 1, (0, 0)),
    ("transposition", (2, 1), 2, (0, 105)),
    ("3-cycle", (3,), 3, (70, 140)),
]

# Q is Example 9.1. At coordinate w in kQ its section is
# l*(-Delta_2 + [0,(1,1,1)]), l=(k-w)/2.
def qcount(k, cycles):
    n = 0
    for d in range(2*k + 1):  # d = k-w
        b = d // 2
        for x in product(range(-b, b+1), repeat=len(cycles)):
            u = 2*sum(a*v for a, v in zip(cycles, x)) + d
            n += (0 <= u <= 3*d and 6*max(x) <= u)
    return n

base = []
for name, cycles, r, _ in types:
    p = len(cycles) + 2  # homogeneous fixed dimension, including w and height
    # Fixed vertices are orbit averages, so the Ehrhart period divides r.
    # This many values determine every degree-(p-1) constituent exactly.
    N = [qcount(k, cycles) for k in range(r*p)]
    num = sum(t**k * sum((-1)**j*comb(p,j)*N[k-r*j]
                        for j in range(k//r+1)) for k in range(r*p))
    detQ = (1-t)**2 * S.prod(1-t**a for a in cycles)
    phiQ = S.cancel(detQ*num/(1-t**r)**p)
    assert S.denom(phiQ) == 1
    base.append(S.Poly(phiQ, t))
    print("Q:", name, "counts", N, "phi", phiQ, "volume", phiQ.subs(t,1))

# Tensor eigenvalues as exponents modulo 210. Check ALL powers of z.
patterns = {}
for name, _, _, eig3 in types:
    for a in range(35):
        ordz = 35//gcd(a,35)
        orders = Counter(210//gcd(210, e + 42*a*i + 30*a*j)
                         for e in eig3 for i in range(1,5) for j in range(1,7))
        factors = {o: n//int(S.totient(o)) for o,n in sorted(orders.items())}
        assert all(factors[o]*S.totient(o) == n for o,n in orders.items())
        key = (name, ordz)
        assert patterns.setdefault(key, factors) == factors
        assert orders[1] == (48 if key == ("id",1) else
                              24 if key == ("transposition",1) else 0)
    for ordz in (1,5,7,35):
        f = patterns[name, ordz]
        moving = S.prod(S.cyclotomic_poly(o,t).subs(t,1)**v
                        for o,v in f.items() if o != 1)
        print("R:", name, "ord(z^a)", ordz, "cyclotomic multiplicities", f,
              "moving determinant at 1", moving)
        if ordz == 35:
            assert moving == 1

tr = [int(p.eval(1)) for p in base]
print("generator-slice traces:", tr, "sign multiplicity:",
      S.Rational(tr[0]-3*tr[1]+2*tr[2],6))

# Normalized identity top term, with the positive Euclidean volume removed.
H = [int(base[0].nth(i)) for i in range(5)]
for j in range(48):
    new = [0]*(len(H)+1)
    for i,c in enumerate(H):
        new[i] += i*c
        new[i+1] += (5+j-i)*c
    H = new
print("leading numerator: positive degrees", [i for i,c in enumerate(H) if c>0],
      "minimum on 1..52", min(H[1:]), "endpoints", (H[1], H[52]))
assert H[0] == 0 and min(H[1:]) > 0

# Bounds at m=1,...,49: coordinates of Q in [-1,1], of R in
# [-2,2] in tensor products of bases e_i-e_last.
B = 2**54 * (2*52+1)**4 * (4*52*49+1)**48
m = 2**1000
print("interpolation bound bit length", B.bit_length(),
      "lower-difference bound bit length", (2**47*B).bit_length(),
      "Newton dominance", (m-48) > 48**2 * 2**810)
assert B < 2**754 and 2**47*B < 2**810
assert (m-48) > 48**2 * 2**810
```
