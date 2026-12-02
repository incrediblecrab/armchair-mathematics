```python
import numpy as np
from math import comb

n, k = 72, 23
N, D = 2*n, n+k
part = np.arange(N) // 48
A = (part[:, None] != part[None, :]).astype(np.int64)
matching = [(u+i, v+i) for u, v in [(0, 48), (72, 96), (120, 24)]
            for i in range(24)]
assert sorted(x for e in matching for x in e) == list(range(N))
for u, v in matching:
    assert A[u, v] == 1
    A[u, v] = A[v, u] = 0
assert np.array_equal(A, A.T) and np.all(A.sum(axis=1) == D)

A2 = A @ A
traces = tuple(int(M.trace()) for M in (A, A2, A2 @ A))
T_H = 48**3 - len(matching)*48
assert traces == (0, N*D, 6*T_H)
print("H: traces =", traces, "triangles =", T_H)

s, d = n+k, 2*k
internal_lb = min(d*abs(2*x-s)//2 for x in range(s+1))
# In a triangle-free nonbipartite graph, a shortest odd cycle of length g
# has at most two neighbors on it per vertex, hence g*delta <= 2*s.
delta_cap = max(2*s//g for g in range(5, s+1, 2))
assert internal_lb > 3 and d-2 > delta_cap
print("minimum internal edges per cut >=", internal_lb,
      "; minimum degree after triangle-edge deletion >=", d-2,
      "; triangle-free nonbipartite degree cap =", delta_cap)

assert all(comb(q, 2) >= q-1 for q in range(4))
edge_sum_lb = 3*d - s
distinct_lb = edge_sum_lb - 2
T_S_lb = 2*distinct_lb - 3*3
cross = (n-k)*(s*d//2)
join_a3_lb = 6*(cross + T_S_lb)
assert join_a3_lb > traces[2]
print("triangles sharing an edge with each chosen triangle >=", distinct_lb,
      "; T(S) >=", T_S_lb)
print("join: crossing triangles =", cross,
      "; trace prefix = (0,", N*D, ", at least", join_a3_lb, ")",
      "; third-trace gap >=", join_a3_lb - traces[2])
```
