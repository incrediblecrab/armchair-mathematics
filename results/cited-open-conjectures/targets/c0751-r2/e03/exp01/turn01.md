```python
from collections import defaultdict
from itertools import combinations

I = (3, 4, 5, 7, 8, 10, 11, 12)
towers = {3, 12}

# Exact coefficients in Q(z), z = exp(2*pi*i/13), on the basis 1,...,z^11.
def cycl(terms):
    v = [0] * 13
    for exponent, coefficient in terms:
        v[exponent % 13] += coefficient
    return tuple(c - v[12] for c in v[:12])

# Translate by p_3 and write r_i = (z^i-z^3)/(z^4-z^3) = sum_{k=0}^{i-4} z^k.
# The translated dot product is h + t Re(r_i) + pi ||e||^2 Im(r_i).
R = {i: cycl((s*k, 1) for k in range(i-3) for s in (1, -1)) for i in I}
B = {i: cycl((s*k, s) for k in range(i-3) for s in (1, -1)) for i in I}
# R = 2 Re(r_i), B = 2i Im(r_i). Transcendence of pi makes their
# constant and pi parts independently comparable for every integer t.
parallel = [(i, j) for i, j in combinations(I, 2) if B[i] == B[j]]
print("Equal pi coefficients among the 28 base pairs:", parallel)
assert parallel == [(3, 4), (8, 12)]

for i, j in parallel:
    ratio = cycl((k, 1) for k in range(i-3, j-3))
    assert tuple(b-a for a, b in zip(R[i], R[j])) == tuple(2*x for x in ratio)
    print((i, j), "collision requires h_i-h_j = t times",
          {k: c for k, c in enumerate(ratio) if c}, "(exponent: coefficient)")
    print("Chord length = 2 sin(k*pi/13), k =", min(j-i, 13-(j-i)))

for t in (1, 2, 3, 8, 13, 64):
    levels = defaultdict(list)
    for i in I:
        for h in range(t+1 if i in towers else 1):
            const = (t*R[i][0] + 2*h,) + tuple(t*c for c in R[i][1:])
            levels[B[i], const].append((i, h))
    collisions = [v for v in levels.values() if len(v) > 1]
    assert collisions == [[(3, t), (4, 0)]]
    print(f"t={t}: N={2*t+8}, m={len(levels)}, repeated level={collisions[0]}")

import sympy as sp
t, alpha, beta, gamma = sp.symbols("t alpha beta gamma", positive=True)
A, Bwidth, C, D = 2*t, 0, 0, 0
W = A + Bwidth + C + D
Q = (alpha-1)*(Bwidth+C) + (beta-1)*(A+Bwidth) + (gamma-1)*(D+C)
print("W =", W, "; Q =", Q, "; Q/W =", sp.cancel(Q/W))
```
