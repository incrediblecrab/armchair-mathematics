```python
from itertools import product
from math import comb, prod
import networkx as nx
import numpy as np

def katona_count(m, t):
    free = (m - t) % 2
    k = m - free
    return (1 << free) * sum(comb(k, j) for j in range((k + t) // 2, k + 1))

def conflicts(u, V, d, p, q):
    z = u + V - d
    return ((np.maximum(z, 0).sum(axis=1) < p) |
            (np.maximum(-z, 0).sum(axis=1) < q))

def exchange(n, p, q, x, a, b, P):
    # Cell order: shared X, old X only, new X only, neither X.
    y = x - a + b
    cells = (x - a, a, b, n - x - b)
    d = np.array(cells, dtype=np.int16)
    U = np.array(list(product(*(range(k + 1) for k in cells))), dtype=np.int16)
    i, j, k, h = U.T
    A = (2*(i+j) >= x+p) & (2*(k+h) <= n-x-q)
    B = (2*(i+k) >= y+p) & (2*(j+h) <= n-y-q)
    coeff = [[comb(m, r) for r in range(m + 1)] for m in cells]
    W = [prod(c[int(r)] for c, r in zip(coeff, u)) for u in U]
    left = np.flatnonzero(B & ~A)
    right = np.flatnonzero(A & ~B)
    L, V = U[left], U[right]
    wl, wr = [W[t] for t in left], [W[t] for t in right]
    supply = sum(wl)
    common = sum(W[t] for t in np.flatnonzero(A & B))
    assert common + sum(wr) == P
    assert common + supply == katona_count(y, p) * katona_count(n-y, q)

    ell = len(left)
    s = ell + len(right)
    t = s + 1
    G = nx.DiGraph()
    G.add_nodes_from(range(t + 1))
    G.add_weighted_edges_from(((s, u, w) for u, w in enumerate(wl)), weight="capacity")
    G.add_weighted_edges_from(((ell+v, t, w) for v, w in enumerate(wr)), weight="capacity")
    for u, profile in enumerate(L):
        G.add_edges_from(((u, ell+int(v)) for v in np.flatnonzero(conflicts(profile, V, d, p, q))),
                         capacity=supply + 1)

    R = nx.algorithms.flow.preflow_push(G, s, t, capacity="capacity")
    flow = R.graph["flow_value"]
    balance = [0] * (t + 1)
    for u, v, data in G.edges(data=True):
        f = R[u][v]["flow"]
        assert isinstance(f, int) and 0 <= f <= data["capacity"]
        balance[u] -= f
        balance[v] += f
    assert balance == [0]*s + [-flow, flow]

    seen, stack = {s}, [s]
    while stack:
        u = stack.pop()
        for v, edge in R[u].items():
            if v not in seen and edge["flow"] < edge["capacity"]:
                seen.add(v)
                stack.append(v)
    assert t not in seen
    chosen = [u for u in range(ell) if u in seen]
    # Recompute the deleted weight against ALL of A, independently of the cut.
    old = np.flatnonzero(A)
    old_profiles = U[old]
    deleted = np.zeros(len(old), dtype=bool)
    for u in chosen:
        deleted |= conflicts(L[u], old_profiles, d, p, q)
    assert not np.any(B[old[deleted]])
    added_weight = sum(wl[u] for u in chosen)
    deleted_weight = sum(W[v] for v in old[deleted])
    gain = added_weight - deleted_weight
    assert gain == supply - flow >= 0
    print(f"x={x} x'={y} (a,b)=({a},{b}) supply={supply} flow={flow} gain={gain}", flush=True)
    if gain:
        witness = (cells, L[chosen].tolist(), added_weight, deleted_weight)
        return gain, witness
    return 0, None

for n, p, q in [(36, 2, 6), (38, 3, 5)]:
    sizes = {x: katona_count(x, p)*katona_count(n-x, q) for x in range(p, n-q+1)}
    P = max(sizes.values())
    opt = [x for x in sizes if sizes[x] == P]
    print(f"CASE {(n,p,q)} product={P} denominator={1<<n} optimal_X={opt}", flush=True)
    best, witness, tested, positive = 0, None, 0, 0
    for x in opt:
        assert (x-p) % 2 == (n-x-q) % 2 == 0
        for a, b in product(range(1, 5), repeat=2):
            y = x - a + b
            if (a > x or b > n-x or abs(y-x) > 2 or not p <= y <= n-q
                    or (y-p) % 2 or (n-y-q) % 2):
                continue
            gain, cert = exchange(n, p, q, x, a, b, P)
            tested += 1
            positive += int(gain > 0)
            if gain > best:
                best, witness = gain, cert
    print(f"SUMMARY {(n,p,q)} tested={tested} positive={positive} max_gain={best} "
          f"max_exchange_size={P+best}", flush=True)
    if witness:
        print("WITNESS (cell sizes, selected B-only profiles, added weight, deleted weight):",
              witness, flush=True)
```
