```python
from collections import Counter
from itertools import product
from math import comb, factorial
import sympy as sp

# Rebuild the smallest witness without assuming the matching-deletion series.
# For each part record positive and negative mass. A lattice point is in sP
# iff total positive = total negative <= s and every part has l1 mass <= s.
def lattice_count(parts, s):
    blocks = {}
    for size in set(parts):
        weights = Counter()
        for v in product(range(-s, s + 1), repeat=size):
            p = sum(max(a, 0) for a in v)
            n = sum(max(-a, 0) for a in v)
            if p + n <= s:
                weights[p, n] += 1
        blocks[size] = list(weights.items())
    dp = {(0, 0): 1}
    for size in parts:
        new = Counter()
        for (p, n), a in dp.items():
            for (u, v), b in blocks[size]:
                if p + u <= s and n + v <= s:
                    new[p + u, n + v] += a*b
        dp = new
    return sum(a for (p, n), a in dp.items() if p == n)

d = 15
z, x, y, r = sp.symbols("z x y r")
M = 2**d * factorial(d)
Q = {}
for k in (7, 8):
    parts = [2]*k + [1]*(16 - 2*k)
    h = [lattice_count(parts, m) for m in range(d + 1)]
    delta = [sum((-1)**j * comb(d+1, j) * h[m-j] for j in range(m+1))
             for m in range(d+1)]
    assert delta == [comb(d,j)**2 - (2*k*comb(13,j-1) if 1 <= j <= 14 else 0)
                     for j in range(d+1)]
    # B(z) = M H((z-1)/2);  M F(y) = 2y Q((2y)^2).
    B = sp.Poly(sum(a*sp.prod(z + 2*j - 2*i - 1 for j in range(1, d+1))
                    for i, a in enumerate(delta)), z)
    assert all(B.nth(j) == 0 for j in range(0, d+1, 2))
    q = sp.Poly(sum((-1)**((d-j)//2)*B.nth(j)*x**((j-1)//2)
                    for j in range(1, d+1, 2)), x)
    Q[k] = q.as_expr()
    print("r, H(0..15), delta:", k, h, delta)
    print("Q content and primitive coefficients (descending):", q.primitive())
    print("Q negative roots, positive roots, gcd degree:",
          q.count_roots(-sp.oo, 0), q.count_roots(0, sp.oo), q.gcd(q.diff()).degree())

F = 2*y*Q[8].subs(x, 4*y*y)/M
v = sp.Rational(5, 8)
L = (F.diff(y).subs(y,v)**2 - F.subs(y,v)*F.diff(y,2).subs(y,v))
print("Independent exact Laguerre value:", L)

# Pin down whether a genuine off-center collision occurs between r=7 and 8.
pencil = sp.Poly(Q[7] + (r-7)*(Q[8]-Q[7]), x, r).primitive()[1].as_expr()
disc = sp.Poly(sp.discriminant(pencil, x), r).primitive()[1]
lo, hi = sp.Integer(7), sp.Integer(8)
print("Discriminant roots in (7,8):", disc.count_roots(lo,hi))
if disc.eval(lo)*disc.eval(hi) < 0:
    for _ in range(10):
        mid = (lo+hi)/2
        if disc.eval(mid) == 0:
            lo = hi = mid
            break
        if disc.eval(lo)*disc.eval(mid) < 0:
            hi = mid
        else:
            lo = mid
    print("Collision parameter bracket:", lo, hi)
```
