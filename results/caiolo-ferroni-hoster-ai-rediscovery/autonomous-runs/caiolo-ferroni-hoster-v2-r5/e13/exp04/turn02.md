```python
from collections import defaultdict
from itertools import combinations
from math import factorial
import networkx as nx
import numpy as np
import sympy as sp

t = sp.Symbol("t")
atlas = nx.graph_atlas_g()
pop = np.array([i.bit_count() for i in range(1 << 21)], dtype=np.int8)

def gamma(rk, n):
    # Section 6.1 minimum-edge labeling, Theorem 4.9: count chains
    # with isolated ascents and a final descent, by number of ascents.
    r = int(rk[-1])
    N = 1 << n
    masks = np.arange(N, dtype=np.int32)
    cl = masks.copy()
    for i in range(n):
        k = 1 << i
        v = rk.reshape(-1, 2*k)
        cl.reshape(-1, 2*k)[:, :k] |= (v[:, :k] == v[:, k:]).astype(np.int32) * k
    flats = masks[cl == masks]
    layers = [flats[rk[flats] == q] for q in range(r+1)]
    idx = np.empty(N, dtype=np.int32)
    # All counts are bounded by n!/(n-r)!, since a cover is determined by its label.
    assert factorial(n)//factorial(n-r) < 2**63
    anyprev = np.zeros((n, 1, 6), dtype=np.int64)
    anyprev[:, 0, 0] = 1
    prev_asc = anyprev
    for q in reversed(range(r)):
        X = layers[q]
        idx[layers[q+1]] = np.arange(len(layers[q+1]), dtype=np.int32)
        down = np.zeros((n, len(X), 6), dtype=np.int64)
        up = np.zeros_like(down)
        for i in range(n):
            k = 1 << i
            Y = cl[X | k]
            diff = X ^ Y
            ok = (diff & -diff) == k
            loc = idx[Y[ok]]
            down[i, ok] = anyprev[i, loc]
            if q != r-1:
                up[i, ok, 1:] = prev_asc[i, loc, :-1]
        if q == 0:
            return tuple(map(int, down[:, 0].sum(axis=0)))
        np.cumsum(down, axis=0, out=down)
        np.cumsum(up[::-1], axis=0, out=up[::-1])
        prev_asc = down
        anyprev = up
        anyprev += down

def summarize(name, rows):
    roots = []
    cuts = [sp.Rational(-1, k) for k in [1, 2, 9, 48]]
    def val(g, c):
        a,b = map(int, sp.fraction(c))
        return sum(v*a**i*b**(5-i) for i,v in enumerate(g))
    for g in set(rows):
        I = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ).intervals(eps=sp.Rational(1,10**6))
        assert len(I) == 5 and all(b < 0 and m == 1 for (a,b),m in I)
        roots.append(I)
    print(name, "objects/distinct", len(rows), len(roots),
          "outward gap bounds j=3,4",
          [(max(I[j-1][0][1] for I in roots), min(I[j][0][0] for I in roots)) for j in [3,4]],
          "min signed numerators at", cuts,
          [min((-1)**i * val(g,c) for g in rows) for i,c in enumerate(cuts)], flush=True)

# Reconstruct the previously logged rank-11 rigidity rows; no larger census.
edges7 = list(combinations(range(7), 2))
full = np.arange(1 << 21, dtype=np.int32)
ind = np.ones(len(full), dtype=bool)
for s in range(4,8):
    for W in combinations(range(7), s):
        k = sum(1 << i for i,(u,v) in enumerate(edges7) if u in W and v in W)
        ind &= pop[full & k] <= 2*s-3
rank7 = np.where(ind, pop, np.int8(0))
for i in range(21):
    k = 1 << i
    v = rank7.reshape(-1, 2*k)
    np.maximum(v[:, :k], v[:, k:], out=v[:, k:])
rig = []
for D in atlas:
    if len(D) != 7:
        continue
    bits = [1 << i for i,e in enumerate(edges7) if D.has_edge(*e)]
    if rank7[sum(bits)] != 11:
        continue
    embedded = np.zeros(1 << len(bits), dtype=np.int32)
    for i,k in enumerate(bits):
        z = 1 << i
        embedded[z:2*z] = embedded[:z] | k
    rig.append(gamma(rank7[embedded], len(bits)))
assert len(rig) == 377
summarize("logged rigidity", rig)

# Reconstruct precisely the logged ten-vertex quartic census. Fix the
# neighbor set A and nonneighbor set B of a root; only cross edges remain.
def quartic10():
    seen = defaultdict(list)
    for A in [g for g in atlas if len(g) == 4]:
        needA = [3 - A.degree(i) for i in range(4)]
        for B in [g for g in atlas if len(g) == 5]:
            needB = [4 - B.degree(i) for i in range(5)]
            if sum(needA) != sum(needB):
                continue
            fixed = ([(9,i) for i in range(4)] + list(A.edges) +
                     [(4+i,4+j) for i,j in B.edges])
            def fill(i, cross):
                if i < 4:
                    avail = [j for j in range(5) if needB[j]]
                    for J in combinations(avail, needA[i]):
                        for j in J:
                            needB[j] -= 1
                        if max(needB) <= 3-i:
                            fill(i+1, cross+[(i,4+j) for j in J])
                        for j in J:
                            needB[j] += 1
                    return
                D = nx.Graph()
                D.add_nodes_from(range(10))
                D.add_edges_from(fixed+cross)
                if not nx.is_connected(D):
                    return
                M = nx.to_numpy_array(D, dtype=np.int64)
                M2 = M@M
                M3 = M2@M
                M4 = M2@M2
                key = tuple(sorted(zip(M3.diagonal(), M4.diagonal(), (M4@M).diagonal(),
                                       (M3@M3).diagonal())))
                if not any(nx.is_isomorphic(D, H) for H in seen[key]):
                    seen[key].append(D)
            fill(0, [])
    return [D for bucket in seen.values() for D in bucket]

graphs = quartic10()
orb = sum(factorial(10)//sum(1 for _ in nx.isomorphism.GraphMatcher(D,D).isomorphisms_iter())
          for D in graphs)
print("quartic classes, labeled orbit sum", len(graphs), orb, flush=True)
assert (len(graphs), orb) == (59, 66462480)
cog = []
for D in graphs:
    edges = list(D.edges)
    n = len(edges)
    N = 1 << n
    rep = np.empty((10,N), dtype=np.uint8)
    rep[:,0] = np.arange(10)
    r = np.empty(N, dtype=np.int8)
    r[0] = 0
    for i,(a,b) in enumerate(edges):
        k = 1 << i
        p = rep[:,:k]
        r[k:2*k] = r[:k] + (p[a] != p[b])
        rep[:,k:2*k] = np.where(p == p[b], p[a], p)
    del rep, p
    cog.append(gamma(pop[:N] - 9 + r[::-1], n))
assert len(set(cog)) == 59
summarize("logged cographic", cog)
for k,expected in [(7,708947864),(35,243493052)]:
    s = 1 if k == 7 else -1
    assert min(s*sum(v*(-1)**i*k**(5-i) for i,v in enumerate(g)) for g in cog) == expected
```
