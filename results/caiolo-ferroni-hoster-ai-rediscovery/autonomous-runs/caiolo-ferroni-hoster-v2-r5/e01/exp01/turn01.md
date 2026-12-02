```python
from itertools import product, combinations
from math import comb, prod
from fractions import Fraction
from sympy.polys.rings import ring
from sympy import ZZ

layers = [[v for v in product(range(3), repeat=4) if sum(v) == k]
          for k in range(7)]

def flag_gamma(n):
    # From a given flat of type u, choose a point only for a 0 -> 1 step.
    edges = {
        (j, v): [(u, prod(n[i] for i in range(4) if u[i] == 0 and v[i] == 1))
                 for u in layers[j] if all(a <= b for a, b in zip(u, v))]
        for k in range(1, 7) for v in layers[k] for j in range(k)
    }
    dp = [{(0, 0, 0, 0): 1}]
    f = [1]
    for mask in range(1, 64):
        k = mask.bit_length()
        prev = mask ^ (1 << (k - 1))
        counts = {v: sum(dp[prev][u] * w for u, w in edges[prev.bit_length(), v])
                  for v in layers[k]}
        dp.append(counts)
        f.append(sum(counts.values()))
    beta = f.copy()
    for bit in (1, 2, 4, 8, 16, 32):
        for mask in range(64):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    G = [0] * 4
    for S in range(32):
        if not (S & (S << 1)):
            G[S.bit_count()] += beta[63 ^ S]
    return tuple(G)

G = [flag_gamma((3,) * j + (2,) * (4 - j)) for j in range(5)]
B = [tuple(sum((-1)**(k-j) * comb(k, j) * G[j][i] for j in range(k+1))
           for i in range(4)) for k in range(5)]
print("G_j, ascending powers of t:", G)
print("B_k = Delta^k G_0, ascending powers of t:", B)

def interpolate(m):
    e = [sum(prod(c) for c in combinations(m, k)) for k in range(5)]
    return tuple(sum(e[k] * B[k][i] for k in range(5)) for i in range(4))

n = (2, 4, 7, 11)
assert interpolate(tuple(a - 2 for a in n)) == flag_gamma(n)

# One symbolic discriminant tests all choices of n4 for every ordered triple.
R, u, v, w, z = ring("u,v,w,z", ZZ)
a, b, c, d = interpolate((u, v, w, z))
D = b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d
coefs = [D.get(exp, 0) for exp in product(range(5), repeat=4)]
assert len(D) == sum(q != 0 for q in coefs)
print("disc in n_i-2: (#positive, #zero, #negative), minimum, constant:",
      (sum(q > 0 for q in coefs), coefs.count(0), sum(q < 0 for q in coefs)),
      min(coefs), coefs[0])
print("constant and leading coefficients of G positive throughout:",
      all(B[0][i] > 0 and all(row[i] >= 0 for row in B) for i in (0, 3)))

# Seek a shorter certificate: two rational separators shared by all five rows.
def scaled_values(t):
    p, q = t.numerator, t.denominator
    return tuple(sum(row[i] * p**i * q**(3-i) for i in range(4)) for row in B)

points = sorted({Fraction(-p, q) for p in range(1, 81) for q in range(1, 81)},
                key=lambda t: (max(-t.numerator, t.denominator), t.denominator, t))
pos, neg = [], []
for t in points:
    vals = scaled_values(t)
    if vals[0] > 0 and min(vals) >= 0:
        pos.append(t)
    if vals[0] < 0 and max(vals) <= 0:
        neg.append(t)
pair = next(((s, t) for s in pos for t in neg if s < t), None)
print("separators (s < t < 0) and denominator-cleared B_k values:",
      [(p, scaled_values(p)) for p in pair] if pair else None)
```
