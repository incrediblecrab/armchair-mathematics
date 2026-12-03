```python
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial
import numpy as np
import sympy as sp

# In the dual of the quotient tensor lattice, an element is a 5-by-7
# matrix with zero row and column sums. Subtracting it from the all-ones
# matrix identifies the polar of B with a transportation polytope.
# Its margins are 7 on each row and 5 on each column.
#
# Encode the support by seven nonempty column masks. For every proper
# nonempty row subset T, feasibility requires 5*(columns confined to T)
# <= 7*|T|. These cut inequalities are sufficient by max-flow/min-cut.
# They are strict before rounding, since gcd(5,7)=1, so a feasible mask
# support admits a flow positive on EVERY allowed edge.
pop = np.array([i.bit_count() for i in range(32)], dtype=np.int16)
T = np.arange(1, 31)
inside = np.array([[(m & int(t)) == m for t in T] for m in range(32)],
                  dtype=np.int16)
caps = 7 * pop[T] // 5
edges = np.zeros(36, dtype=np.int64)

# Restore the labels of the seven columns from adjacent equalities in
# their sorted list. All tallies use integer arithmetic.
weight = []
for eq in range(64):
    lengths = [1]
    for j in range(6):
        if (eq >> j) & 1:
            lengths[-1] += 1
        else:
            lengths.append(1)
    w = factorial(7)
    for n in lengths:
        w //= factorial(n)
    weight.append(w)
weight = np.array(weight, dtype=np.int64)
total = 0

for v in range(1, 32):
    tail = np.array(list(combinations_with_replacement(range(v, 32), 4)),
                    dtype=np.uint8)
    confined = inside[tail].sum(axis=1, dtype=np.int16)
    nedge = pop[tail].sum(axis=1, dtype=np.int16)
    eq = (tail[:, 0] == v).astype(np.uint8) << 2
    for j in range(3):
        eq |= (tail[:, j] == tail[:, j + 1]).astype(np.uint8) << (3 + j)
    for a, b in combinations_with_replacement(range(1, v + 1), 2):
        ok = (confined <= caps - inside[a] - inside[b] - inside[v]).all(axis=1)
        w = weight[eq | int(a == b) | (int(b == v) << 1)]
        total += int(w.sum())
        np.add.at(edges, nedge[ok] + pop[a] + pop[b] + pop[v], w[ok])
assert total == 31**7
assert not any(edges[:11]) and tuple(edges[34:36]) == (35, 1)

# Every feasible support is connected, so a support with e edges gives a
# dual face of dimension e-11. The vertices are supported on trees.
# Killing the entries on a tree by integral row/column shifts identifies
# its 24 complementary tensor generators with a lattice basis. Thus
# coning the boundary of B to zero is a unimodular triangulation.
hB = [0] * 25
for e in range(11, 36):
    for j in range(e - 10):
        hB[35-e+j] += int(edges[e]) * (-1)**j * comb(e-11, j)
assert hB == hB[::-1] and sum(hB) == edges[11] and min(hB) == 1
print("B feasible supports by edge count 11..35:", edges[11:].tolist())
print("B h*:", hB, "normalized volume:", sum(hB))

# Recompute the Chalmers core Q (Example 9.1) from its seven vertices.
verts = [(0, 0, 0, 1)]
for i in range(3):
    verts += [tuple(b - int(i == j) for j in range(3)) + (-1,) for b in (0, 1)]
V = sp.Matrix(verts)
normals = set()
for inds in combinations(range(7), 4):
    A = V[list(inds), :]
    if A.det():
        n = A.inv() * sp.ones(4, 1)
        if max(V*n) <= 1:
            assert all(x.q == 1 for x in n)
            normals.add(tuple(map(int, n)))
print("Q facet normals, all at offset 1:", sorted(normals))

t = sp.symbols("t")
Q = []
for cycles in [(1, 1, 1), (2, 1), (3,)]:
    c, r = len(cycles), max(cycles)
    D = r*(c+2)
    counts = []
    for k in range(D):
        count = 0
        for coords in product(range(-k, k+1), repeat=c+1):
            x = tuple(u for u, n in zip(coords, cycles) for _ in range(n)) + (coords[-1],)
            count += all(sum(a*b for a, b in zip(normal, x)) <= k for normal in normals)
        counts.append(count)
    # The fixed polytope has dimension c+1 and denominator dividing r
    # (average each vertex over the cyclic group). Thus D terms suffice.
    H = sum(t**k * sum((-1)**j * comb(c+2, j) * counts[k-r*j]
                        for j in range(k//r+1)) for k in range(D))
    det = (1-t)**2 * sp.prod(1-t**ell for ell in cycles)
    phi = sp.Poly(sp.cancel(H * det / (1-t**r)**(c+2)), t)
    Q.append(int(phi.eval(1)))
    print("Q cycles", cycles, "fixed counts", counts,
          "numerator, ascending", list(reversed(phi.all_coeffs())))
print("Q volume traces:", Q, "sign multiplicity:", sp.Rational(Q[0]-3*Q[1]+2*Q[2], 6))
```
