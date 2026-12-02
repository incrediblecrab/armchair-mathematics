```python
from math import comb
from functools import cache
from fractions import Fraction
import sympy as S

# Independent flag-h computation, symbolic in m, for all markings at once.
m = S.symbols("m")
def poly(x):
    return S.Poly(x, m, domain=S.ZZ)
zero, one = poly(0), poly(1)
powers = [poly(m**i) for i in range(10)]

@cache
def stir(b, c):
    if c < 0 or c > b:
        return 0
    if b == 0:
        return int(c == 0)
    return c*stir(b-1, c) + stir(b-1, c-1)

@cache
def step(b, c):
    full = sum((comb(b,z)*stir(b-z,c)*powers[b-z-c]
                for z in range(b-c+1)), zero)
    # Before first hitting zero set {i}, i must survive alone with no zero block.
    waiting = stir(b-1,c-1)*powers[b-c]
    hit = stir(b-1,c)*powers[b-c-1]
    return full, waiting, hit

full_flags, bad_flags = [], []
for mask in range(256):
    b = 9
    full, waiting, bad = one, one, zero
    for c in [9-r for r in range(1,9) if mask & (1 << (r-1))] + [0]:
        D,W,T = step(b,c)
        full, waiting, bad = full*D, waiting*W, bad*D + waiting*T
        b = c
    full_flags.append(full)
    bad_flags.append(bad)

def gamma(f):
    beta = f[:]
    for j in range(8):
        for mask in range(256):
            if mask & (1 << j):
                beta[mask] -= beta[mask ^ (1 << j)]
    g = [zero]*5
    for s in range(128):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[255 ^ s]
    return g

F, B = gamma(full_flags), gamma(bad_flags)
# A flag can visit a singleton zero set for at most one coordinate.
G = {k: [f-(9-k)*b for f,b in zip(F,B)] for k in range(10)}
known = {
    1:[18243225,1279035366,10158332464,13403929728,1599897600],
    4:[24324300,1699988622,13411022368,17561954496,2079866880],
    8:[32432400,2261259630,17747942240,23105987520,2719825920]
}
for k,v in known.items():
    assert [p.eval(2) for p in G[k]] == v
assert all(p.degree() <= 8 for g in G.values() for p in g)
for k in (0,9):
    print("k, gamma at m=2:",k,[p.eval(2) for p in G[k]])
print("coefficient of m^8, k=0 and k=9:",
      [[p.nth(8) for p in G[k]] for k in (0,9)])

ends = [[p.shift(2) for p in G[k]] for k in (0,9)]  # polynomials in h=m-2
def minima(a,b,sgn):
    # For b>0: sgn*b^4*G(-a/b). For (a,b)=(1,0): leading coefficient.
    out = []
    for g in ends:
        p = sum((sgn*(-a)**i*b**(4-i)*g[i] for i in range(5)), zero)
        out.append(min(p.nth(j) for j in range(9)))
    return out

print("t=0, endpoint coefficient minima:",minima(0,1,1))
grid = sorted({Fraction(a,b) for a in range(1,33) for b in range(1,129)},
              key=lambda q:(q.numerator+q.denominator, q.denominator))
for low,high,sgn,first in [
    (0,Fraction(1,8),-1,Fraction(1,16)),
    (Fraction(1,8),1,1,Fraction(1,4)),
    (Fraction(7,8),32,-1,Fraction(2))
]:
    for q in [first]+[q for q in grid if low < q < high]:
        mins = minima(q.numerator,q.denominator,sgn)
        if min(mins)>0:
            print("t, sign, endpoint signed coefficient minima:",-q,sgn,mins)
            break
    else:
        print("no common coefficientwise separator in",low,high)
print("t=-infinity, leading coefficient minima:",minima(1,0,1))
```
