```python
from math import comb, factorial, prod
from fractions import Fraction
import sympy as sp

q, x = sp.symbols("q x")
def P(a):
    return sp.Poly(a, q, domain=sp.ZZ)
Q, zero, one = P(q), P(0), P(1)

gauss = {(0, 0): one}
for n in range(1, 8):
    for k in range(n + 1):
        gauss[n, k] = (gauss.get((n-1, k), zero)
                       + Q**(n-k) * gauss.get((n-1, k-1), zero))

# B[i][j] is the coefficient of binom(m,j) in gamma_i.
B = [[zero for j in range(7)] for i in range(4)]
stable = [s for s in range(32) if not (s & (s << 1))]
for t in range(64):
    rev = [7-r for r in range(6, 0, -1) if t & (1 << (r-1))]
    k = rev[-1] if rev else 0
    flags = prod((gauss[b, a] for a, b in zip(rev, rev[1:])), start=one)
    for s in stable:
        if s & t:
            continue
        i = s.bit_count()
        sign = (-1)**(6-i-t.bit_count())
        for j in range(k+1):
            B[i][j] += sign * (-1)**j * flags * gauss[7-j, k-j]

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def numeric_basis(p):
    return [[int(h.eval(p)) for h in row] for row in B]

def gamma(rows, m):
    v = [comb(m, j) for j in range(7)]
    return [sum(a*b for a, b in zip(row, v)) for row in rows]

def certificate(p, m, g):
    H = sp.Poly(sum(v*x**i*(1+x)**(6-2*i) for i, v in enumerate(g)), x)
    print("p,m =", p, m, "gamma (ascending) =", g, "disc =", disc(g))
    print("H (ascending) =", H.all_coeffs()[::-1],
          "distinct negative roots =", H.count_roots(-sp.oo, 0))

# On m=q-1 clear all denominators by scaling G by 6!.
fall = [one]
for j in range(1, 7):
    fall.append(fall[-1]*(Q-j))
dense = [sum((h*f*(720//factorial(j)) for j, (h, f) in
              enumerate(zip(row, fall))), start=zero) for row in B]
D = disc(dense)
content, prim = D.primitive()
assert content > 0 and D != zero
print("dense slice: (degree, leading coefficient) for 720*gamma_i:",
      [(h.degree(), h.LC()) for h in dense])
print("disc(720*G): degree, content, primitive leading coefficient:",
      D.degree(), content, prim.LC())
shift = prim.shift(11)
print("primitive disc(q+11): coefficient signs (negative,zero,positive):",
      tuple(sum(sp.sign(c) == s for c in shift.all_coeffs()) for s in (-1, 0, 1)))
print("real roots of dense discriminant (rational isolators, multiplicities):",
      prim.intervals(eps=sp.Rational(1, 1000)), flush=True)

rows11 = numeric_basis(11)
g11 = gamma(rows11, 10)
assert [int(h.eval(11)) for h in dense] == [720*v for v in g11]
assert int(D.eval(11)) == 720**4 * disc(g11)
certificate(11, 10, g11)

count = 0
worst = None
for p in sp.primerange(11, 252):
    rows = numeric_basis(p)
    for m in range(p-1, 6, -1):
        g = gamma(rows, m)
        delta = disc(g)
        if min(g) <= 0 or delta <= 0:
            certificate(p, m, g)
            raise SystemExit
        count += 1
        score = Fraction(delta, (g[1]*g[2])**2)
        if worst is None or score < worst[0]:
            worst = (score, p, m)
print("all gamma_i and discriminants strictly positive:", count, "pairs")
print("smallest disc/(gamma_1*gamma_2)^2:", worst)
```
