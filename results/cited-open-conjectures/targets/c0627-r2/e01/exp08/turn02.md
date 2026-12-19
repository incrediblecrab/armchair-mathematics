```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import comb
import networkx as nx
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

# Test every 22-full-edge internal core up to isomorphism, initially not
# using the bridge or the ten additional copies needed at the threshold.
q = 9
atlas = nx.graph_atlas_g()

@lru_cache(None)
def tables(n):
    E = list(combinations(range(n), 2))
    P = np.array(list(product(range(3), repeat=n)), dtype=np.int16)
    S, T = P == 1, P == 2
    sign = T.astype(np.int16) - S
    B = np.array([(T[:, u] & ~S[:, v]).astype(np.int16) +
                  (T[:, v] & ~S[:, u]) for u, v in E]).T
    bits = 1 << np.arange(n)
    rm = (P == 0) @ bits
    groups = [np.flatnonzero(rm == r) for r in range(1 << n)]
    parity = np.array([i.bit_count() & 1 for i in range(1 << n)], dtype=np.int16)
    A = np.array([[int(v in e) for e in E] for v in range(n)], dtype=np.int16)
    return E, np.ascontiguousarray(sign.T), B, bits, groups, parity, A

class FullCore:
    def __init__(self, G):
        n = len(G)
        E, self.sign, B, self.bits, groups, parity, A = tables(n)
        self.cap = np.array([8 * int(G.has_edge(u, v)) for u, v in E], dtype=np.int16)
        self.A = A
        self.d = A @ self.cap
        hi = self.d // q
        self.H = np.indices(tuple(map(int, hi + 1)), dtype=np.int16).reshape(n, -1).T
        self.tot = self.H.sum(axis=1)
        b = B @ self.cap
        self.lim = np.broadcast_to(b // q, (1 << n, len(b))).copy()
        adj = [sum(1 << v for v in G[u]) for u in range(n)]
        masks = np.arange(1 << n)
        for r, cols in enumerate(groups):
            rem, components = r, []
            while rem:
                comp = 0
                frontier = rem & -rem
                while frontier:
                    bit = frontier & -frontier
                    comp |= bit
                    frontier = (frontier | (adj[bit.bit_length()-1] & rem)) & ~comp
                components.append(comp)
                rem ^= comp
            if len(components) >= 2:
                # All capacities are even. The odd-component count depends
                # only on h mod 2. For <=1 component, slack parity suffices.
                tau = sum(parity[masks & comp] for comp in components)
                self.lim[:, cols] = (b[None, cols] - tau[:, None]) // q
        self.memo = {}

    def find(self, t):
        if t in self.memo:
            return self.memo[t]
        assert t % 2 == 0
        hs = self.H[self.tot == t]
        if len(hs):
            dist = ((hs.astype(np.int64) * int(self.d.sum()) - t * self.d) ** 2).sum(axis=1)
            hs = hs[np.argsort(dist, kind="stable")]
        answer = None
        for start in range(0, len(hs), 24):
            block = hs[start:start+24]
            pm = (block % 2) @ self.bits
            good = np.flatnonzero(((block @ self.sign) <= self.lim[pm]).all(axis=1))
            if len(good):
                answer = tuple(map(int, block[good[0]]))
                break
        self.memo[t] = answer
        return answer

def label(G):
    return nx.to_graph6_bytes(G, header=False).decode().strip()

def extract(C, h):
    target = q * np.array(h)
    res = milp(np.arange(1, len(C.cap)+1), integrality=np.ones(len(C.cap)),
               bounds=Bounds(0, C.cap), constraints=LinearConstraint(C.A, target, target))
    assert res.success
    x = np.rint(res.x).astype(int)
    assert np.all((0 <= x) & (x <= C.cap)) and np.array_equal(C.A @ x, target)
    return x.tolist()

left = {}
for G in atlas:
    if len(G) == 5 and G.number_of_edges() >= 1:
        C = FullCore(G)
        vals = {t: h for t in range(0, min(22, int(C.tot.max())) + 1, 2)
                if (h := C.find(t)) is not None}
        left.setdefault(G.number_of_edges(), []).append((label(G), vals, C))

failures, example = [], None
total_types = 0
for m in sorted(left):
    L = left[m]
    common = sorted(set.intersection(*(set(vals) for _, vals, _ in L)))
    rights = [G for G in atlas if len(G) == 7 and G.number_of_edges() == 22-m]
    hits = Counter()
    missed = 0
    for G in rights:
        R = FullCore(G)
        pending = set(range(len(L)))
        todo = {22-t for _, vals, _ in L for t in vals}
        while pending and todo:
            scores = {t: sum(22-t in L[i][1] for i in pending) for t in todo}
            t = max(todo, key=lambda a: (scores[a] > 0, -abs(a-(22-m)), scores[a], -a))
            if not scores[t]:
                break
            todo.remove(t)
            hr = R.find(t)
            if hr is None:
                continue
            matched = {i for i in pending if 22-t in L[i][1]}
            hits[t] += len(matched)
            if example is None and m == 8 and matched:
                i = min(matched)
                gl, vals, C = L[i]
                example = (gl, label(G), vals[22-t], hr, extract(C, vals[22-t]), extract(R, hr))
            pending -= matched
        missed += len(pending)
        failures.extend((m, L[i][0], label(G), sorted(L[i][1])) for i in sorted(pending))
    total_types += len(L) * len(rights)
    print("left_edges", m, "common_left_totals", common, "pair_types", len(L)*len(rights),
          "certified_by_right_total", sorted(hits.items()), "failed", missed, flush=True)

print("core pair types", total_types, "labeled cores", comb(31, 22),
      "failed types", len(failures), "first failures", failures[:12])
print("example (graph6s, quotient profiles, lexicographic internal multiplicities)", example)
```
