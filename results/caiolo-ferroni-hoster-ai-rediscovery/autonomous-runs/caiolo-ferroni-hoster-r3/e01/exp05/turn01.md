```python
from fractions import Fraction
from itertools import product
import sympy as sp

q, x = sp.symbols("q x")
edges = list(product(range(3), range(3, 7)))
flats = {}
for mask in range(1 << len(edges)):
    comp = list(range(7))
    for i, (u, v) in enumerate(edges):
        if mask >> i & 1 and comp[u] != comp[v]:
            a, b = comp[u], comp[v]
            comp = [a if c == b else c for c in comp]
    closure = sum(1 << i for i, (u, v) in enumerate(edges) if comp[u] == comp[v])
    flats[closure] = 7 - len(set(comp))

levels = [[F for F, d in flats.items() if d == r] for r in range(7)]
print("Base flat counts by rank:", list(map(len, levels)))

base_flags = {}
for mask in range(32):
    ways = {0: 1}
    for r in range(1, 6):
        if mask >> (r - 1) & 1:
            ways = {J: sum(n for F, n in ways.items() if F & J == F)
                    for J in levels[r]}
    base_flags[mask] = sum(ways.values())

# Split each cone flag after its last graph flat. Choosing the functional
# there determines all earlier functionals by restriction.
alpha = []
for mask in range(64):
    ranks = [r for r in range(1, 7) if mask >> (r - 1) & 1]
    coeff = [0] * 7
    for j in range(len(ranks) + 1):
        projected = ranks[:j] + [r - 1 for r in ranks[j:]]
        base_mask = sum(1 << (r - 1) for r in set(projected) if 0 < r < 6)
        coeff[ranks[j - 1] if j else 0] += base_flags[base_mask]
    alpha.append(sp.Poly.from_list(coeff[::-1], q, domain=sp.ZZ))

beta = alpha.copy()
for i in range(6):
    for mask in range(64):
        if mask >> i & 1:
            beta[mask] -= beta[mask ^ (1 << i)]

zero = sp.Poly(0, q, domain=sp.ZZ)
G = [zero] * 4
for S in range(32):
    if not (S & (S << 1)):
        G[S.bit_count()] += beta[63 ^ S]

# Independent check from Definitions 2.4, 2.8 and 3.1:
# U_st=(-x)^d, V_st=(-1)^d, K=U^{-1}V, H*=B^{-1}U,
# B=(xU-V)/(x-1). Expand the inverse over strict chains. For a fixed
# interior flag combine the two terms in which B^{-1} ends at its last
# interior flat (bottom for an empty flag) or at the top.
def bracket(n):
    return sp.Poly.from_list([1] * n, x, domain=sp.ZZ)

direct = [zero] * 7
for mask, count in enumerate(alpha):
    ranks = [0] + [r for r in range(1, 7) if mask >> (r - 1) & 1]
    weight = (-1)**mask.bit_count() * bracket(7 - ranks[-1])
    for a, b in zip(ranks, ranks[1:]):
        weight *= bracket(b - a + 1)
    for k in range(7):
        direct[k] += count * weight.nth(k)

for k in range(7):
    assert direct[k] == sum((G[i] * sp.binomial(6 - 2*i, k - i)
                             for i in range(4) if i <= k <= 6 - i), zero)

print("Gamma coefficients in ascending powers of z:")
for g in G:
    print(sp.factor(g.as_expr()))
print("H* at q=2, ascending powers of x:", [h.eval(2) for h in direct])

d, c, b, a = G
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("Discriminant degree, D(2), leading coefficient:", D.degree(), D.eval(2), D.LC())
shifted = D.shift(2)
print("Minimum coefficient of D(q+2):", min(shifted.all_coeffs()))
print("Discriminant isolating intervals on [2,infinity):",
      D.intervals(inf=2, eps=sp.Rational(1, 1000)))

# Look for two rational separators giving a smaller all-q certificate.
gs = [g.shift(2) for g in G]
samples = sorted({Fraction(-m, n) for m in range(1, 33) for n in range(1, 33)},
                 key=lambda t: (abs(t.numerator) + t.denominator, t))
pos, neg = [], []
for t in samples:
    m, n = t.numerator, t.denominator
    p = sum((g * (m**i * n**(3-i)) for i, g in enumerate(gs)), zero)
    if p.eval(0) > 0 and min(p.all_coeffs()) >= 0:
        pos.append((t, p))
    if p.eval(0) < 0 and max(p.all_coeffs()) <= 0:
        neg.append((t, p))
pair = next(((u, v) for u in pos for v in neg if u[0] < v[0]), None)
if pair:
    for t, p in pair:
        print("Separator z, coefficients of denom(z)^3 Gamma(q+2,z), ascending:",
              t, [p.nth(i) for i in range(7)])
```
