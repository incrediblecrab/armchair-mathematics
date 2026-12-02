```python
from functools import cache
from math import comb, factorial
from fractions import Fraction
import sympy as sp
from sympy.polys.rings import ring

R, u, v = ring("u,v", sp.ZZ)
n, q = 7 + u, 3 + v
one, zero = R.one, R.zero

@cache
def below(kind, s, mask):
    if not mask:
        return one
    d = mask.bit_length()
    rest = mask ^ (1 << (d - 1))
    f = zero
    if d <= s:
        count = comb(s, d) * (q**d if kind == "W" else 1)
        f += count * below("T", d, rest)
    if kind == "W" and 1 <= d - 1 < s:
        f += comb(s, d - 1) * below("W", d - 1, rest)
    return f

# B[i] = 720 binom(n,i); the common scale keeps every coefficient integral.
B = []
falling = one
for i in range(7):
    B.append((720 // factorial(i)) * falling)
    falling *= n - i

h = [720 * one]
for mask in range(1, 64):
    d = mask.bit_length()
    rest = mask ^ (1 << (d - 1))
    f = B[d] * q**d * below("T", d, rest)
    if d >= 2:
        f += B[d - 1] * below("W", d - 1, rest)
    h.append(f)

for i in range(6):
    for m in range(64):
        if m & (1 << i):
            h[m] = h[m] - h[m ^ (1 << i)]

# Thm 4.9: complement is in [6], stable set is in [5].
G = [zero for _ in range(4)]
for s in range(32):
    if not (s & (s << 1)):
        k = s.bit_count()
        G[k] = G[k] + h[63 ^ s]

d, c, b, a = G
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def summary(P):
    return (len(P), sum(z < 0 for z in P.values()), min(P.values()), P.get((0, 0), 0))

print("In u=n-7,v=q-3: (#terms,#negative,min nonzero coefficient,constant)")
for i, p in enumerate(G):
    print("720 gamma", i, summary(p))
print("720^4 disc", summary(D), "bidegree", D.degree(u), D.degree(v))

def at(P, U, V):
    return sum(int(z) * U**i * V**j for (i,j), z in P.items())

print("gamma(7,3), ascending:", [at(p,0,0)//720 for p in G])
print("disc(7,3):", at(D,0,0)//720**4)

# Look for two simple rational sign separators valid simultaneously on the quadrant.
rats = sorted({Fraction(j,k) for j in range(1,21) for k in range(1,33)},
              key=lambda r:(r.numerator+r.denominator, r.denominator, r.numerator))
pos, neg = [], []
for r in rats:
    j, k = r.numerator, r.denominator
    p = sum((G[i] * ((-j)**i * k**(3-i)) for i in range(4)), zero)
    if p.get((0,0), 0) > 0 and min(p.values()) > 0:
        pos.append(r)
    if p.get((0,0), 0) < 0 and max(p.values()) < 0:
        neg.append(r)
pair = next(((p,m) for p in pos for m in neg if p > m), None)
print("universal separators (-p gives positive, -m negative):", pair)

N = sp.Symbol("N")
for Q in [3, 4, 10]:
    coeff = [0] * (D.degree(u) + 1)
    for (i,j), z in D.items():
        coeff[i] += int(z) * (Q-3)**j
    P = sp.Poly.from_list(coeff[::-1], N, domain=sp.ZZ).shift(-7).primitive()[1]
    iso = P.intervals(eps=sp.Rational(1,100))
    print("q", Q, "all real disc roots in n (interval,multiplicity):", iso,
          "sign at +infinity:", sp.sign(P.LC()))
    for ((lo,hi), _) in iso:
        for t in range(max(7,int(sp.floor(lo))-1), max(7,int(sp.ceiling(hi))+2)):
            if P.eval(t) < 0:
                print("COUNTEREXAMPLE n,q:", t,Q, "gamma:", [at(g,t-7,Q-3)//720 for g in G],
                      "disc:", at(D,t-7,Q-3)//720**4)
```
