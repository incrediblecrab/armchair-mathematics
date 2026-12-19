```python
from math import comb
import base64
import zlib
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def T(m, t):
    d = m - (m - t) % 2
    return (1 << (m - d)) * sum(comb(d, j) for j in range((d - t) // 2 + 1))

def split_weights(weights):
    # SciPy uses int32 arc capacities. Clones have identical neighbors.
    owner, cap = [], []
    for i, w in enumerate(weights):
        w = int(w)
        while w:
            k = min(w, 1 << 30)
            owner.append(i)
            cap.append(k)
            w -= k
    return np.array(owner, dtype=np.intp), np.array(cap, dtype=np.int64)

def splice(n, p, q, a, b, h, M, sizeQ):
    # Cell order: both intersection blocks, P only, Q only, neither.
    m = (h, a - h, b - h, n - a - b + h)
    shape = tuple(v + 1 for v in m)
    x = np.indices(shape, dtype=np.int16).reshape(4, -1).T
    W = np.ones(len(x), dtype=np.int64)
    for k, v in enumerate(m):
        W *= np.array([comb(v, i) for i in range(v + 1)], dtype=np.int64)[x[:, k]]

    P = (2*(x[:, 0]+x[:, 1]) >= a+p) & (2*(x[:, 2]+x[:, 3]) <= n-a-q)
    Q = (2*(x[:, 0]+x[:, 2]) >= b+p) & (2*(x[:, 1]+x[:, 3]) <= n-b-q)
    assert int(W[P].sum()) == M and int(W[Q].sum()) == sizeQ
    L, D = np.flatnonzero(Q & ~P), np.flatnonzero(P & ~Q)
    supply = int(W[L].sum())
    if not supply:
        return (h, 0, 0, 0)

    y, z = x[L], x[D]
    hits = np.zeros((len(L), len(D)), dtype=np.int16)
    misses = np.zeros_like(hits)
    for k, v in enumerate(m):
        delta = y[:, k, None] + z[None, :, k] - v
        hits += np.maximum(delta, 0)
        misses += np.maximum(-delta, 0)
    conflict = (hits < p) | (misses < q)
    del hits, misses

    li, lc = split_weights(W[L])
    di, dc = split_weights(W[D])
    i, j = np.nonzero(conflict[np.ix_(li, di)])
    d0 = 1 + len(li)
    sink = d0 + len(di)
    rows = np.r_[np.zeros(len(li), dtype=np.intp), 1+i, d0+np.arange(len(di))]
    cols = np.r_[1+np.arange(len(li)), d0+j, np.full(len(di), sink, dtype=np.intp)]
    # Strictly more than any feasible flow through the conflict arc.
    caps = np.r_[lc, np.minimum(lc[i], dc[j])+1, dc]
    G = csr_matrix((caps.astype(np.int32), (rows, cols)), shape=(sink+1, sink+1))
    f = maximum_flow(G, 0, sink, method="dinic").flow.astype(np.int64)
    residual = G.astype(np.int64) - f
    balance = np.asarray(f.sum(axis=1)).ravel()
    value = int(balance[0])
    assert not np.any((f + f.T).data) and np.all(residual.data >= 0)
    assert not np.any(balance[1:-1]) and balance[-1] == -value
    assert 0 <= value <= supply

    gain = supply - value
    if gain:
        residual.eliminate_zeros()
        reached = np.zeros(sink+1, dtype=bool)
        reached[breadth_first_order(residual, 0, directed=True,
                                    return_predecessors=False)] = True
        assert not reached[sink]
        R = np.unique(li[reached[1:d0]])
        N = np.any(conflict[R], axis=0)
        added, removed = int(W[L[R]].sum()), int(W[D[N]].sum())
        assert added - removed == gain > 0
        mask = np.zeros(len(x), dtype=np.uint8)
        mask[L[R]] = 1
        encoded = base64.b64encode(zlib.compress(np.packbits(mask, bitorder="little").tobytes())).decode()
        print("WITNESS", dict(n=n, p=p, q=q, a=a, b=b, h=h, cells=m, M=M,
                              added=added, removed=removed, size=M+gain,
                              R_C_order_little_bit_zlib_base64=encoded), flush=True)
    return (h, supply, value, gain)

for n, p, q in [(30, 2, 2), (32, 3, 3), (37, 2, 5)]:
    scores = {a: T(a, p)*T(n-a, q) for a in range(p, n-q+1)}
    M = max(scores.values())
    opt = [a for a, v in scores.items() if v == M and (a-p) % 2 == 0]
    print("CASE", (n, p, q), "M", M, "maximizing admissible a", opt, flush=True)
    for a in opt:
        if p == q and n-a in opt and a > n-a:
            continue  # Complementing every member exchanges the two block sizes.
        for b in (a-2, a, a+2):
            assert b in scores and (n-b-q) % 2 == (b-p) % 2 == 0
            lo, hi = max(0, a+b-n), min(a, b)
            results = [splice(n, p, q, a, b, h, M, scores[b]) for h in range(lo, hi+1)]
            print("a,b", (a, b), "|Q|", scores[b], "overlaps", (lo, hi),
                  "saturated", sum(g == 0 for _, _, _, g in results), "/", len(results),
                  "max gain", max(r[3] for r in results),
                  "midpoint (h, |Q\\P|, checked flow, gain)", results[len(results)//2],
                  flush=True)
```
