```python
from collections import Counter
from fractions import Fraction as F
import networkx as nx

cores = {
    "T": [-1, 0, 1, 2, 1, 0, 5, 5, 0],
    "C": [-1, 0, 0, 0, 1, 1, 2, 2, 3],
}

def seed(p):
    g = nx.Graph((p[v], v) for v in range(1, 9))
    hosts = [v for v in range(9) for _ in range(3 - g.degree(v))]
    assert len(hosts) == 11
    return g, hosts

for name, p in cores.items():
    g, hosts = seed(p)
    cuts = []
    for u, v in list(g.edges):
        g.remove_edge(u, v)
        k = len(nx.node_connected_component(g, v))
        cuts.append(min(k, 9-k))
        g.add_edge(u, v)
    for i, v in enumerate(hosts, 9):
        g.add_edge(v, i)
    leaf_W = sum(nx.shortest_path_length(g, u, v)
                 for u in range(9, 20) for v in range(u+1, 20))
    print(name, "small cut sizes", sorted(cuts),
          "core W", sum(k*(9-k) for k in cuts), "leaf W", leaf_W)

class Grafts:
    def __init__(self, core, t):
        _, hosts = seed(core)
        self.p = core.copy()
        self.shift = [0]*9
        self.twins = [0]*9
        for host in hosts:
            parent = host
            for a in range(t+1):
                self.p.append(parent)
                self.shift.append(a)          # cell has 2**a vertices
                self.twins.append(int(a > 0)) # children per parent: 1 or 2
                parent = len(self.p)-1
        self.n = sum(1 << a for a in self.shift)
        assert self.n == 11*(1 << (t+1))-2

    def apply(self, x):
        # Exact distance-matrix action on a cell-constant vector.
        s = x.copy()
        for v in range(len(s)-1, 0, -1):
            s[self.p[v]] += s[v] << self.twins[v]
        y = [0]*len(s)
        y[0] = sum(s[v] << self.shift[v] for v in range(1, len(s)))
        for v in range(1, len(s)):
            y[v] = y[self.p[v]] + s[0] - 2*s[v]
        return y

    def dot(self, x, y):
        return sum((u*v) << a for u, v, a in zip(x, y, self.shift))

    def bounds(self):
        # On 1-perp, x'Dx = -2 sum_e (sum_{i on one side of e} x_i)^2.
        # Thus D has only one positive eigenvalue, so D^2 - rho D is PSD.
        # Rayleigh and this PSD inequality give the two exact bounds below.
        x = [1]*len(self.p)
        while True:
            y = self.apply(x)
            xy = self.dot(x, y)
            yield (F(xy, self.n*self.dot(x, x)),
                   F(self.dot(y, y), self.n*xy))
            x = y

samples = {0, 1, 4, 16, 32, 64, 128, 333, 512}
first_k = Counter()
need_power = []
scale = 10**9
for t in sorted(set(range(334)) | samples):
    q = 1 << (t+1)
    n = 11*q-2
    T, C = (Grafts(cores[name], t).bounds() for name in ("T", "C"))
    separated = False
    for k in range(25):
        lt, ut = next(T)
        lc, uc = next(C)
        if k == 0:
            assert lt-lc == F(4*q*q, n*n)
            if lt <= uc:
                need_power.append(t)
        lo, hi = lt-uc, ut-lc
        if not separated and lo > 0:
            separated = True
            if t <= 333:
                first_k[k] += 1
        if separated and t not in samples:
            break
        floor_lo = (scale*lo).__floor__()
        ceil_hi = (scale*hi).__ceil__()
        if separated and ceil_hi-floor_lo <= 1:
            print("t", t, "k", k, "10^9 normalized gap in", (floor_lo, ceil_hi))
            break
    else:
        raise AssertionError(("unresolved", t, lo, hi))
print("first separating k, all t=0..333:", sorted(first_k.items()))
print("heights not separated by k=0:", need_power)
print("limiting normalized gap", F(2*(282-280), 11**2))
```
