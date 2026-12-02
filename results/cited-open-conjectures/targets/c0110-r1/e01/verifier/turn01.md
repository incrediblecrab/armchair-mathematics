```python
import numpy as np
from itertools import combinations

n, k = 72, 23
N, D = 2*n, n+k
part = np.arange(N) // 48
A = (part[:, None] != part[None, :]).astype(np.int64)
omitted = []
for i in range(24):
    omitted.extend([(i, 48+i), (48+24+i, 96+i), (96+24+i, 24+i)])
for u, v in omitted:
    assert A[u, v] == A[v, u] == 1
    A[u, v] = A[v, u] = 0

def prefix(M):
    M2 = M @ M
    return tuple(int(np.trace(P)) for P in (M, M2, M2 @ M))

assert np.array_equal(A, A.T) and not A.diagonal().any()
print("omissions, distinct endpoints:", len(omitted), len({v for e in omitted for v in e}))
print("H order, degrees, traces:", N, np.unique(A.sum(axis=1)).tolist(), prefix(A))

s, d, z = n+k, 2*k, n-k
# A circulant witnesses nonemptiness of the inner class; it need not be minimal.
x = np.arange(s)
delta = (x[:, None] - x[None, :]) % s
B = ((0 < np.minimum(delta, s-delta)) & (np.minimum(delta, s-delta) <= d//2)).astype(np.int64)
assert (B.sum(axis=1) == d).all()
J = np.ones((N, N), dtype=np.int64)
J[:z, :z], J[z:, z:] = 0, B
mixed = z * (s*d//2)
assert prefix(J) == (0, N*D, 6*mixed + prefix(B)[2])
print("join mixed triangles:", mixed)

# Every cut of an odd-order d-regular graph leaves at least d/2 internal
# edges. Deleting a triangle's three edges cannot make it bipartite.
# The residual minimum degree exceeds the triangle-free nonbipartite bound 2s/5.
print("internal edges per cut >=", d//2, "; 5*(d-2), 2*s:", 5*(d-2), 2*s)
assert s % 2 and d//2 > 3 and 5*(d-2) > 2*s

# Each triangle has 3(d-2) incidences to s-3 outside vertices. Each
# incidence beyond the first at a vertex gives at least one more triangle
# sharing an edge with the original triangle.
family_min = 1 + 3*(d-2) - (s-3)
U = frozenset((0, 1, 2))
overlap_max = 0
for V in (frozenset((3, 4, 5)), frozenset((0, 3, 4))):
    overlap = sum(len(U & W) >= 2 and len(V & W) >= 2
                  for W in map(frozenset, combinations(U | V, 3)))
    overlap_max = max(overlap_max, overlap)
inner_min = 2*family_min - overlap_max
join_min = 6*(mixed + inner_min)
print("family size >=, overlap <=, inner triangles >=:", family_min, overlap_max, inner_min)
print("join a3 >=, gap from H >=:", join_min, join_min - prefix(A)[2])
```
