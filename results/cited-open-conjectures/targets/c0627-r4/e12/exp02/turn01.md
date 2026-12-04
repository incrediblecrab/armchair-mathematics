```python
from collections import Counter
from itertools import product
from math import comb

import numpy as np
import sympy as sp

x = sp.symbols("x")
phi = sp.Poly(sum(x**j for j in range(11)), x, modulus=3)
factors = sp.factor_list(phi)[1]
assert len(factors) == 2 and all(g.degree() == 5 and e == 1 for g, e in factors)
f = min(tuple(int(a) % 3 for a in g.all_coeffs()) for g, _ in factors)
low = np.array(f[:0:-1])  # constant through quartic coefficient
v = np.array([1, 0, 0, 0, 0])
cols = []
for _ in range(11):
    cols.append(v)
    v = (np.r_[0, v[:-1]] - v[-1] * low) % 3
H = np.array(cols)
assert np.array_equal(v, H[0]) and np.array_equal(H[:5], np.eye(5, dtype=int))

grid = np.array(list(product(range(3), repeat=5)))
radix = np.array([81, 27, 9, 3, 1])
shift = [{a: ((grid + a * col) % 3) @ radix for a in (-1, 1)} for col in H]
choices = [((2, 1), (1, 2))] * 3 + [((2, 0), (1, 1), (0, 2))] * 8

hist = Counter()
by_mixed = [Counter() for _ in range(9)]
best, argmin = comb(25, 10) + 1, None
layer_mass = comb(25, 10)

def visit(i, dp, total, profile, mixed):
    global best, argmin
    if i == 11:
        assert int(dp[:, 10].sum()) == layer_mass
        n = int(dp[total, 10])
        hist[n] += 1
        by_mixed[mixed][n] += 1
        if n < best:
            best, argmin = n, profile
        return
    for p, m in choices[i]:
        child, target = dp, total
        for sign in (1,) * p + (-1,) * m:
            nxt = child.copy()
            nxt[:, 1:] += child[shift[i][-sign], :-1]
            child = nxt
            target = shift[i][sign][target]
        visit(i + 1, child, target, profile + ((p, m),),
              mixed + int(i >= 3 and p == m))

dp = np.zeros((243, 11), dtype=np.int64)
dp[0, 0] = 1
visit(0, dp, 0, (), 0)
assert hist.total() == 2**3 * 3**8
assert all(h.total() == 8 * comb(8, j) * 2**(8-j) for j, h in enumerate(by_mixed))

# Independent direct length-15 count, using every polynomial multiple of f of degree <= 10.
words = np.array([np.convolve(a, f[::-1]) % 3 for a in product(range(3), repeat=6)])
assert np.unique(words, axis=0).shape == (729, 11) and not np.any((words @ H) % 3)
weights = Counter(np.count_nonzero(words, axis=1).tolist())
assert min(w for w in weights if w) == 5 and weights[5] == 132

ways = np.zeros((729, 16), dtype=np.int64)
ways[:, 0] = 1
for i, (p, m) in enumerate(argmin):
    nxt = np.zeros_like(ways)
    for u in range(p + 1):
        for v in range(m + 1):
            d = u + v
            mult = comb(p, u) * comb(m, v) * (words[:, i] == (u-v) % 3)
            nxt[:, d:] += mult[:, None] * ways[:, :16-d]
    ways = nxt
direct = int(ways[:, 15].sum())
assert direct == best

print("f descending coefficients:", f)
print("profiles:", hist.total(), "zero hits:", hist[0])
print("minimum N15:", best, "attainers:", hist[best], "maximum:", max(hist))
print("attaining profile (+,-), directions 0..10:", argmin)
print("direct length-15 check:", direct, "relation weights:", sorted(weights.items()))
print("mixed pairs among directions 3..10 / profiles / minimum:",
      [(j, h.total(), min(h)) for j, h in enumerate(by_mixed)])
```
