```python
from functools import cache
from math import comb
import sympy as sp

@cache
def G(i, a, q):
    if a < 0 or a > i:
        return 0
    if a == 0 or a == i:
        return 1
    return G(i-1, a-1, q) + q**a * G(i-1, a, q)

def gamma(family, q, y):
    I = 4 if family == "trunc" else 3

    def right(j, b):
        if family == "PGxPG":
            return G(j, b, y)
        if b == j:
            return 1
        return comb(y if j == 4 else j, b)

    @cache
    def flags(i, j, mask):
        if not mask:
            return 1
        h = mask.bit_length()
        rest = mask ^ (1 << (h-1))
        return sum(G(i, a, q) * right(j, h-a) * flags(a, h-a, rest)
                   for a in range(max(0, h-j), min(i, h)+1))

    beta = [flags(I, 4, m) for m in range(64)]
    for bit in (1, 2, 4, 8, 16, 32):
        for m in range(64):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[63 ^ s]
    flags.cache_clear()
    return tuple(g)

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def differences(row):
    ans = []
    while row:
        ans.append(row[0])
        row = [b-a for a, b in zip(row, row[1:])]
    return ans

u, v = sp.symbols("u v")
def poly(x):
    return sp.Poly(x, u, v, domain=sp.QQ)

def basis(z, degree):
    p = [poly(1)]
    for i in range(degree):
        p.append(p[-1] * poly((z-i)/(i+1)))
    return p

def interpolate(table, U, V):
    along_v = [differences(row) for row in table]
    return sum((c * U[i] * V[j] for j, col in enumerate(zip(*along_v))
                for i, c in enumerate(differences(list(col))) if c), poly(0))

assert gamma("PGxPG", 1, 1) == (1, 114, 720, 272)
for family, y0, du, dv in [("trunc", 5, 6, 3), ("PGxPG", 2, 3, 6)]:
    # u=q-2, v=n-5 or s-2. Degrees follow from the complete-flag
    # q-multinomial degrees and the single departure from uniform rank 4.
    vals = [[gamma(family, 2+i, y0+j) for j in range(dv+1)] for i in range(du+1)]
    U, V = basis(u, du), basis(v, dv)
    g = [interpolate([[entry[k] for entry in row] for row in vals], U, V)
         for k in range(4)]
    for Q, Y in [(2, y0), (11, 17), (37, 101)]:
        actual = gamma(family, Q, Y)
        assert tuple(p.eval({u: Q-2, v: Y-y0}) for p in g) == actual
    D = disc(g)
    print(family, "base parameters", (2, y0), "Gamma ascending", vals[0][0],
          "discriminant", disc(vals[0][0]))
    for label, p in zip(("g0", "g1", "g2", "g3", "disc"), [*g, D]):
        co = p.coeffs()
        print(label, "bidegree", p.degree_list(), "nonzero terms", len(co),
              "negative terms", sum(1 for c in co if c < 0),
              "minimum nonzero coefficient", min(co), "constant", p.TC())
    for Q in (2, 3, 5, 16, 101):
        section = D.eval(u, Q-2)
        print("q =", Q, "distinct discriminant roots in v>=0:",
              section.count_roots(0, sp.oo))
```
