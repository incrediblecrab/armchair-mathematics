```python
from math import comb
from fractions import Fraction
from itertools import product
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

GRAY = np.array([0, 1, 3, 2])
POPC = np.array([0, 1, 1, 2])

class Grid:
    def __init__(self, a, b, c, d):
        n = a + b + c + 2
        A, B, C = min(a, d), min(b, d), min(c, d)
        shape = (A+1, B+1, C+1, 4)
        ids = np.arange(np.prod(shape), dtype=np.int32).reshape(shape)
        self.m = m = ids.size
        self.s, self.t = 2*m, 2*m+1
        i, h, k, z = np.indices(shape).reshape(4, -1)
        self.i, self.j, self.k, self.z = i, B-h, k, z
        self.errors = i + self.j + k
        self.weights = np.array([comb(a, x) for x in range(A+1)])[i] * \
                       np.array([comb(b, x) for x in range(B+1)])[self.j] * \
                       np.array([comb(c, x) for x in range(C+1)])[k]
        self.d = d
        self.total = sum(comb(n, h) for h in range(d+1))
        assert self.total + 1 < 2**31
        steps = [(ids[:-1], ids[1:]), (ids[:, :-1], ids[:, 1:]),
                 (ids[:, :, :-1], ids[:, :, 1:]),
                 (ids[..., ::2], ids[..., 1::2]), (ids[..., :2], ids[..., 2:])]
        u = np.concatenate([p.ravel() for p, q in steps])
        v = np.concatenate([q.ravel() for p, q in steps])
        # Left-to-routing takes a strict step; routing can then move farther up.
        nodes = ids.ravel()
        rows = np.concatenate([u, u+m, np.full(m, self.s), nodes+m])
        cols = np.concatenate([v+m, v+m, nodes, np.full(m, self.t)])
        caps = np.concatenate([np.full(2*u.size, self.total+1), np.ones(2*m)]).astype(np.int32)
        self.net = csr_matrix((caps, (rows, cols)), shape=(2*m+2, 2*m+2))
        self.net.sort_indices()
        self.left = slice(self.net.indptr[self.s], self.net.indptr[self.s+1])
        self.right = self.net.indptr[m+1:2*m+1]-1
        assert np.all(self.net.indices[self.right] == self.t)

    def solve(self, mixed, phase, certificate=False):
        g = GRAY[(self.i + (self.j//2 if mixed else 0) + phase) % 4]
        w = self.weights * (self.errors + POPC[self.z ^ g] <= self.d)
        assert int(w.sum()) == self.total
        self.net.data[self.left] = w
        self.net.data[self.right] = w
        flow = maximum_flow(self.net, self.s, self.t)
        width = self.total - int(flow.flow_value)
        if not certificate:
            return width
        residual = self.net - flow.flow
        residual.eliminate_zeros()
        reach = np.zeros(2*self.m+2, dtype=bool)
        reach[breadth_first_order(residual, self.s, directed=True, return_predecessors=False)] = True
        chosen = np.flatnonzero((w > 0) & reach[:self.m] & ~reach[self.m:2*self.m])
        assert int(w[chosen].sum()) == width
        profiles = [tuple(map(int, row)) for row in
                    zip(self.i[chosen], self.j[chosen], self.k[chosen], self.z[chosen])]
        for p, q in product(profiles, repeat=2):
            assert p == q or not (p[0] <= q[0] and p[1] >= q[1] and
                                  p[2] <= q[2] and p[3] & q[3] == p[3])
        return width, profiles

def sweep():
    count = 0
    print("G=(00,01,11,10), cyclic. Records: (width,bound,d,|X|,phase); |Y|=n-2-|X|.")
    for n in range(10, 31):
        best = {}
        for d in range(4, (n-2)//2+1):
            bound = comb(n, d)
            for a in range(1, n-2):
                b = n-2-a
                grid = Grid(a, b, 0, d)
                for mixed, phase in product(range(2), range(4)):
                    w = grid.solve(mixed, phase)
                    count += 1
                    if w > bound:
                        print("HIT n,d,a,b,c,mixed,phase,total,flow,width,profiles",
                              n,d,a,b,0,mixed,phase,grid.total,grid.total-w,
                              grid.solve(mixed, phase, True), flush=True)
                        return
                    for group in (["all","balanced"] if 4*min(a,b) >= n-2 else ["all"]):
                        key = mixed, group
                        row = (Fraction(w,bound), (w,bound,d,a,phase))
                        if key not in best or row[0] > best[key][0]:
                            best[key] = row
        print(n, "i:", best[0,"all"][1], "mixed:", best[1,"all"][1],
              "balanced i/mixed:", best[0,"balanced"][1], best[1,"balanced"][1], flush=True)
    print("Exact optimizations:", count, "; no excess.")
sweep()
```
