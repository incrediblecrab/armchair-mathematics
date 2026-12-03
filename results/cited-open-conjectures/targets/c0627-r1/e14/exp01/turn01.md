```python
from itertools import product
from math import comb, prod
import numpy as np

K = range(3)
subsets = [tuple(i for i in K if mask >> i & 1) for mask in range(1, 8)]
cuts = list(product(subsets, repeat=2))
A = np.array([[int(i in I and j in J) for i, j in product(K, repeat=2)]
              for I, J in cuts], dtype=np.int64)
demand = np.array([[len(I) + (a in I) + len(J) + (b in J) - 4
                    for I, J in cuts] for a, b in product(K, repeat=2)])

def scores(h, n):
    # One row per capacity profile; one output column per high-margin pair.
    capacity = h @ A.T
    return np.column_stack([
        (capacity[:, v > 0] - n * v[v > 0]).min(axis=1) for v in demand
    ])

for n in (9, 27, 81, 243, 729, 2187):
    s, q = n // 3, n*n
    delta = np.diag([n*(s-1), n*s, n*s])
    delta[0, 0] += n-5
    M = q-1-delta
    h = M // n
    assert delta.sum() == q-5 and (delta // n).sum() == n-1
    assert M.sum() == 8*q-4
    slacks = scores(h.reshape(1, 9), n)[0]
    assert slacks.max() == 2*s-2

    Y = s*np.array([[2,2,2], [2,1,0], [2,0,1]])
    x = n*Y
    assert np.all((0 <= x) & (x <= M)) and x.sum() == 4*q
    assert np.all(x % n == 0)  # x_ij * nW_ij = 0 modulo q, cellwise
    assert np.all(x.sum(axis=0) % q == 0) and np.all(x.sum(axis=1) % q == 0)
    print("n, q, Phi:", n, q, int(slacks.max()))
    if n == 9:
        print("all nine margins' minimum slacks:", slacks.reshape(3,3).tolist())
        print("M:", M.tolist(), "selected:", x.tolist())
        print("indexed contribution:", prod(comb(int(m), int(t))
                                             for m, t in zip(M.flat, x.flat)))

def compositions(D, cells):
    if cells == 1:
        yield (D,)
    else:
        for i in range(D+1):
            for tail in compositions(D-i, cells-1):
                yield (i,) + tail

# Exhaust all divided loss matrices, even ones not realizable at a given d.
for n in (3, 9):
    results = []
    for D in range(n):
        L = np.array(list(compositions(D, 9)), dtype=np.int64)
        phi = scores(n-1-L, n).max(axis=1)
        assert len(L) == comb(D+8, 8)
        assert phi.min() == n-3-D//3
        results.append((D, len(L), int(phi.min())))
    print("n =", n, "(D, profiles, worst Phi):", results)

# Exact affine check for all n>=3, not extrapolation. By symmetry put
# the least-deficient row and column at 0 and give them the high margins.
# A cut contained in either high line loses <=floor(D/3); all others
# lose <=D<=n-1. Subtract the desired lower bound n-3-floor(D/3)
# in the first case, and the stronger n-3 in the second.
checked = 0
for (I, J), v in zip(cuts, demand[0]):
    if v <= 0:
        continue
    area = len(I)*len(J)
    if I == (0,) or J == (0,):
        slope, intercept = area-int(v)-1, 3-area
    else:
        slope, intercept = area-int(v)-2, 4-area
    assert slope >= 0 and 3*slope + intercept >= 0
    checked += 1
print("positive-demand cuts certified for every n>=3:", checked)
```
