```python
from collections import Counter
from itertools import product
from math import comb
import sympy as S

# For a sum-zero vector let T be its total positive mass. Hall's theorem
# leaves max(0, max_part(p+n-T)) units without a direct edge. Each such
# unit takes two edges via another part. Thus membership in sP is exactly
# T <= s and p+n <= s in every part.
def lattice_count(parts, s):
    dp = {(0, 0): 1}
    for size in parts:
        local = Counter()
        for v in product(range(-s, s+1), repeat=size):
            p = sum(x for x in v if x > 0)
            n = -sum(x for x in v if x < 0)
            if p+n <= s:
                local[p, n] += 1
        nxt = Counter()
        for (p, n), a in dp.items():
            for (u, v), b in local.items():
                if p+u <= s and n+v <= s:
                    nxt[p+u, n+v] += a*b
        dp = nxt
    return sum(a for (p, n), a in dp.items() if p == n)

x, y = S.symbols("x y")
def rebuild(parts):
    d = sum(parts)-1
    counts = [lattice_count(parts, s) for s in range(d+1)]
    h = [sum((-1)**k*comb(d+1,k)*counts[j-k] for k in range(j+1))
         for j in range(d+1)]
    r = parts.count(2)
    assert h == [comb(d,j)**2 - (2*r*comb(d-2,j-1) if 0 < j < d else 0)
                 for j in range(d+1)]
    H = S.interpolate(list(enumerate(counts)), x)
    F = S.Poly(((-S.I)**d * H.subs(x, -S.Rational(1,2)+S.I*y)).expand(),
               y, domain=S.QQ)
    print("parts", parts, "counts", counts, "numerator", h)
    print("degree", F.degree(), "distinct real roots", F.count_roots(-S.oo,S.oo),
          "gcd(F,F') degree", F.gcd(F.diff()).degree())
    return F

f = rebuild((2,)*6)
g = rebuild((2,)*5+(1,))
q = S.Rational(3,4)
a, b, c, e = (p.eval(q) for p in (f, f.diff(), g, g.diff()))
W = b*c-a*e
print("q, f, f', g, g', W:", q, a, b, c, e, W)
assert W == -S.Rational(6247430192961677,54617404480935690240)
```
