```python
from math import comb
import sympy as sp

# For each deleted pair, tabulate its total positive and negative mass (p,q).
# Enforce p+q <= s locally; enforce balanced total mass M <= s at the end.
def lattice_count(s):
    ways = {(0, 0): 1}
    pair = [(p, q, 2 if p and q else p+q+1)
            for p in range(s+1) for q in range(s+1-p)]
    for _ in range(8):
        new = {}
        for (u, v), a in ways.items():
            for p, q, b in pair:
                if u+p <= s and v+q <= s:
                    key = (u+p, v+q)
                    new[key] = new.get(key, 0) + a*b
        ways = new
    return sum(ways.get((m, m), 0) for m in range(s+1))

d = 15
h = [lattice_count(s) for s in range(d+1)]
delta = [sum((-1)**j * comb(16,j) * h[k-j] for j in range(k+1))
         for k in range(d+1)]
assert delta == [comb(15,k)**2 - (16*comb(13,k-1) if 1 <= k <= 14 else 0)
                 for k in range(16)]
print("Direct lattice counts:", h)
print("h*:", delta)

# Interpolate independently of the numerator, using forward differences.
x, y, z = sp.symbols("x y z")
row = h[:]
H = sp.Poly(0, x, domain=sp.QQ)
basis = sp.Poly(1, x, domain=sp.QQ)
for j in range(d+1):
    H += row[0]*basis
    row = [b-a for a,b in zip(row, row[1:])]
    basis = (basis*sp.Poly(x-j, x, domain=sp.QQ)).mul_ground(sp.Rational(1,j+1))
assert H.degree() == d
F = sp.Poly((sp.I**(-d)*H.as_expr().subs(x, -sp.S.Half+sp.I*y)).expand(),
            y, domain=sp.QQ)
cut = sp.Rational(5,8)
v, v1, v2 = F.eval(cut), F.diff().eval(cut), F.diff().diff().eval(cut)
L = v1**2-v*v2
assert L == -sp.Rational(17755638562383814277651779054440389159224729,
                         206727796417566118940785181036416002844262400)
print("At 5/8: F, F', F'', Laguerre =", v, v1, v2, L)

Q = sp.Poly.from_list([F.nth(k) for k in range(15,0,-2)], z, domain=sp.QQ)
assert F.as_expr() == (y*Q.as_expr().subs(z,y*y)).expand()
assert Q.gcd(Q.diff()).degree() == 0 and Q.eval(0) != 0
S = Q.sturm()
print("Sturm signs for Q at 0 and +infinity:",
      [sp.sign(p.eval(0)) for p in S], [sp.sign(p.LC()) for p in S])
```
