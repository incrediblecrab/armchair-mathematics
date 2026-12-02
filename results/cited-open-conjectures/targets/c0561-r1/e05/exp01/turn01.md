```python
from math import comb, lcm
import numpy as np
from scipy.sparse import csr_matrix

n, d, k = 12, 5, 6
V = (1 << n) - 1
layers = [[x for x in range(V + 1) if x.bit_count() == r] for r in range(n + 1)]
D, A = (np.array(layers[r], dtype=np.int64) for r in (d, k))
pop = np.array([x.bit_count() for x in range(V + 1)])
W = csr_matrix(((D[:, None] & A) == D[:, None]).astype(np.int64))
U = csr_matrix(((D[:, None] & A) == 0).astype(np.int64))

# Rational right inverse of W, with denominators cleared.
from fractions import Fraction
f = [Fraction(0)] * (d + 1)
f[d] = Fraction(1, n - d)
for t in range(d - 1, -1, -1):
    f[t] = -Fraction(d - t, n - 2*d + t) * f[t + 1]
q = lcm(*(x.denominator for x in f))
v = np.array([int(q*x) for x in f])
R = v[pop[A[:, None] & D]]
assert np.array_equal(W @ R, q * np.eye(len(D), dtype=np.int64))
print("W and U shape:", W.shape, "right inverse denominator and numerators:", q, v.tolist())

# Write each upper row as a rational combination of lower rows, and conversely.
b = lcm(*(comb(k-j, d-j) for j in range(d+1)))
g = np.array([sum((-1)**j * comb(t, j) * (b // comb(k-j, d-j))
                  for j in range(t+1)) for t in range(d+1)])
G = g[pop[D[:, None] & D]]
assert np.array_equal(W.T @ G, b * U.T.toarray())
assert np.array_equal(U.T @ G, b * W.T.toarray())
print("two-way row transfer denominator and numerators:", b, g.tolist())

# For every missing trace T on a representative six-set S, certify a
# rational combination of W rows isolating column S after deleting that trace.
S = (1 << k) - 1
lower = {}
for u in range(S):
    j = u.bit_count()
    lower[u] = ((D & u) == u).astype(np.int64) * (b // comb(k-j, d-j))
for t in range(S + 1):
    c = np.zeros(len(D), dtype=np.int64)
    for u, row in lower.items():
        if u & t == t:
            c -= (-1)**(k-u.bit_count()) * row
    rhs = (A == S).astype(np.int64) - (-1)**(k-t.bit_count()) * ((A & S) == t).astype(np.int64)
    assert np.array_equal(W.T @ c, b * rhs)
print("missing-trace identities:", S+1, "checked on columns each:", len(A),
      "six-sets covered by relabeling:", len(A))

# A mixed-rank stress test: the middle family contains a complementary
# pair, so checking only missing full and empty traces would not suffice.
P, Q = S, V ^ S
L = 1 | (15 << 6)
H = V ^ L
M = [a for a in layers[k]
     if (a == Q or (a & P).bit_count() > 3 or ((a & P).bit_count() == 3 and a & 1))
     and a & L != L and a & H != a]
F = [L, *M, H]
assert all(x == y or x & y != x for x in F for y in F)
shattered, both_extremes = [], 0
for r in range(k + 1):
    count = 0
    for s in layers[r]:
        tr = {a & s for a in F}
        count += len(tr) == 1 << r
        if r == k:
            both_extremes += 0 in tr and s in tr
    shattered.append(count)
assert shattered[-1] == 0 and P in M and Q in M
print("mixed test rank counts:", [1, len(M), 1], "on ranks:", [5, 6, 7])
print("shattered counts on ranks 0..6:", shattered,
      "six-sets realizing both empty and full traces:", both_extremes)
```
