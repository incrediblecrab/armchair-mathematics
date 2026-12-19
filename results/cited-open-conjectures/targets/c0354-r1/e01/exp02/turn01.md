```python
from collections import deque
from itertools import product, groupby
from math import comb, prod

import networkx as nx
import numpy as np
from networkx.algorithms.flow import preflow_push

def katona(m, t):
    free = (m - t) % 2
    k = m - free
    return (1 << free) * sum(comb(k, j) for j in range((k + t) // 2, k + 1))

def runs(profiles):
    out = []
    for prefix, group in groupby(sorted(profiles), key=lambda u: u[:3]):
        vals = [u[3] for u in group]
        for _, seq in groupby(enumerate(vals), key=lambda kv: kv[1] - kv[0]):
            interval = [v for _, v in seq]
            out.append((*prefix, interval[0], interval[-1]))
    return out

def splice(n, p, q, m, b, c, P):
    h = m - b + c
    d = (m - b, b, c, n - m - c)  # both, first only, second only, neither
    coeff = [[comb(k, j) for j in range(k + 1)] for k in d]
    old, new, common = {}, {}, {}
    for u in product(*(range(k + 1) for k in d)):
        i, j, k, l = u
        first = 2*(i+j) >= m+p and 2*(k+l) <= n-m-q
        second = 2*(i+k) >= h+p and 2*(j+l) <= n-h-q
        if first or second:
            dest = common if first and second else old if first else new
            dest[u] = prod(row[v] for row, v in zip(coeff, u))

    W = sum(new.values())
    C = sum(common.values())
    assert C + sum(old.values()) == P
    assert C + W == katona(h,p) * katona(n-h,q)

    L, R = list(new), list(old)
    offset = len(L)
    s, t = offset + len(R), offset + len(R) + 1
    G = nx.DiGraph()
    G.add_weighted_edges_from(((s,i,new[u]) for i,u in enumerate(L)), weight="capacity")
    G.add_weighted_edges_from(((offset+j,t,old[v]) for j,v in enumerate(R)), weight="capacity")
    rv = np.array(R, dtype=np.int16)
    sizes = np.array(d, dtype=np.int16)
    for i, u in enumerate(L):
        z = rv + np.asarray(u, dtype=np.int16) - sizes
        bad = (np.maximum(z,0).sum(axis=1) < p) | (np.maximum(-z,0).sum(axis=1) < q)
        G.add_weighted_edges_from(((i,offset+int(j),W+1) for j in np.flatnonzero(bad)),
                                  weight="capacity")

    res = preflow_push(G,s,t)
    flow = res.graph["flow_value"]
    # Verify an integer feasible flow and a cut of identical capacity.
    for a in res:
        assert sum(e["flow"] for e in res[a].values()) == (
            flow if a == s else -flow if a == t else 0)
    for a,b1,e in G.edges(data=True):
        f = res[a][b1]["flow"]
        assert isinstance(f,int) and 0 <= f <= e["capacity"] and res[b1][a]["flow"] == -f

    seen, queue = {s}, deque([s])
    while queue:
        a = queue.popleft()
        for v,e in res[a].items():
            if v not in seen and e["flow"] < e["capacity"]:
                seen.add(v)
                queue.append(v)
    assert t not in seen
    assert flow == sum(e["capacity"] for a in seen for v,e in G[a].items() if v not in seen)
    best = P + W - flow
    print("b,c =", (b,c), "second-exclusive =", W, "cut =", flow,
          "retained =", best, "gain =", best-P, flush=True)

    if best > P:
        added = [u for i,u in enumerate(L) if i in seen]
        removed = [v for j,v in enumerate(R) if offset+j in seen]
        kept = list(common) + added + [v for j,v in enumerate(R) if offset+j not in seen]
        assert P + sum(new[u] for u in added) - sum(old[v] for v in removed) == best
        a = np.array(kept, dtype=np.int16)
        mins = [n,n]
        for u in a:
            z = a + u - sizes
            mins[0] = min(mins[0], int(np.maximum(z,0).sum(axis=1).min()))
            mins[1] = min(mins[1], int(np.maximum(-z,0).sum(axis=1).min()))
        assert mins[0] >= p and mins[1] >= q
        print("WITNESS cells =", d, "start with first product; each tuple is (i,j,k,l_min,l_max)")
        print("remove =", runs(removed), "\nadd =", runs(added))
        print("exact minima (intersection, common omissions) =", mins, flush=True)

for n,p,q in [(36,3,5),(44,4,8)]:
    counts = {m: katona(m,p)*katona(n-m,q) for m in range(p,n-q+1)}
    P = max(counts.values())
    opt = [m for m,v in counts.items() if v == P and (m-p)%2 == 0]
    print("n,p,q =", (n,p,q), "product maximum =", P, "optimal admissible |X| =", opt, flush=True)
    for m in opt:
        for b,c in product(range(1,6), repeat=2):
            if c-b in (-2,0,2) and b <= m and c <= n-m and p <= m-b+c <= n-q:
                splice(n,p,q,m,b,c,P)
```
