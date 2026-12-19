```python
from math import comb
from hashlib import sha256
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def katona(m, t):
    e = (m-t) % 2
    return (1 << e) * sum(comb(m-e, j) for j in range((m-e-t)//2 + 1))

splits = {m: katona(m, 2)*katona(30-m, 4) for m in range(2, 27)}
P = max(splits.values())
print("product", P, "maximizing splits", [m for m in splits if splits[m] == P])
assert P == 102094470

# Profile ID = (6*trace + a)*17 + b; low bits are the first triple.
t, a, b = np.indices((512, 6, 17), dtype=np.int16).reshape(3, -1)
pc = np.array([x.bit_count() for x in range(512)], dtype=np.int16)
w = np.array([comb(5, i) for i in range(6)])[a] * np.array([comb(16, i) for i in range(17)])[b]
par = sum(((pc[(t >> (3*j)) & 7] % 2) << j) for j in range(3))
quota = (2*a + pc[t] >= 10) & (2*b + 9-pc[t] >= 23)

def minima(i, j):
    A, B = a[i] + a[j] - 5, b[i] + b[j] - 16
    I = pc[t[i] & t[j]] + np.maximum(A, 0) + np.maximum(-B, 0)
    Z = pc[511 ^ (t[i] | t[j])] + np.maximum(-A, 0) + np.maximum(B, 0)
    return I, Z

def check_retained(ids):
    # For each trace, use the worst corner if present, else all its profiles.
    ids = np.sort(ids)
    groups = np.split(ids, np.flatnonzero(np.diff(t[ids])) + 1)
    result = []
    for z in (0, 1):
        reps = []
        for g in groups:
            aa, bb = a[g], b[g]
            corner = g[(aa == (aa.max() if z else aa.min())) &
                       (bb == (bb.min() if z else bb.max()))]
            reps.append(corner if len(corner) else g)
        r = np.concatenate(reps)
        result.append(min(int(minima(r[k:k+32, None], r)[z].min())
                          for k in range(0, len(r), 32)))
    assert result[0] >= 2 and result[1] >= 4
    return tuple(result)

packets = [(par == p) & quota for p in range(8)]
print("packet size and exact pair minima, parity masks 0..7:",
      [(int(w[h].sum()), check_retained(np.flatnonzero(h))) for h in packets])

digest = sha256()
print("layout parity outside_profiles outside_weight flow gain max_tied_or_winning_outside_weight retained_minima")
for layout in [(1,1,1), (0,1,2), (0,0,3)]:
    X = sum(((1 << d)-1) << (3*j) for j, d in enumerate(layout))
    prod = (a + pc[t & X] >= 5) & (b + 6-pc[t & (511 ^ X)] >= 13)
    assert w[prod].sum() == P
    prod_min = check_retained(np.flatnonzero(prod))
    for p, h in enumerate(packets):
        out = np.flatnonzero(h & ~prod)
        anc = np.flatnonzero(prod & ~h)
        m, n = len(out), len(anc)
        W = int(w[out].sum())
        rows, cols = [], []
        for k in range(0, m, 32):
            I, Z = minima(out[k:k+32, None], anc)
            u, v = np.nonzero((I < 2) | (Z < 4))
            rows.append(u+k)
            cols.append(v)
        u, v = np.concatenate(rows), np.concatenate(cols)
        s, d = m+n, m+n+1
        g = csr_matrix((np.r_[w[out], np.full(len(u), W+1), w[anc]],
                        (np.r_[np.full(m, s), u, m+np.arange(n)],
                         np.r_[np.arange(m), m+v, np.full(n, d)])),
                       shape=(d+1, d+1))
        sol = maximum_flow(g, s, d, method="dinic")
        F, val = sol.flow, int(sol.flow_value)
        balance = np.asarray(F.sum(axis=1)).ravel()
        residual = (g-F).tocsr()
        residual.eliminate_zeros()
        assert (F+F.T).count_nonzero() == 0 and np.all(residual.data >= 0)
        assert np.all(balance[:s] == 0) and tuple(balance[s:]) == (val, -val)

        # Largest source side of a minimum cut: this also detects nonempty ties.
        side = np.ones(d+1, dtype=bool)
        side[breadth_first_order(residual.T.tocsr(), d, directed=True,
                                 return_predecessors=False)] = False
        assert side[s] and not side[d] and not np.any(side[u] & ~side[m+v])
        add, drop = out[side[:m]], anc[side[m:s]]
        gain = W-val
        assert int(w[add].sum()-w[drop].sum()) == gain
        kept = prod.copy()
        kept[add], kept[drop] = True, False
        assert w[kept].sum() == P+gain
        mm = check_retained(np.flatnonzero(kept)) if len(add) else prod_min

        f = F[:m, m:s].tocoo()
        pos = f.data > 0
        triples = np.column_stack((out[f.row[pos]], anc[f.col[pos]], f.data[pos]))
        triples = triples[np.lexsort((triples[:,1], triples[:,0]))]
        digest.update(np.array([*layout, p, len(triples)], dtype="<u4").tobytes())
        digest.update(triples.astype("<u4").tobytes())
        print(layout, p, m, W, val, gain, int(w[add].sum()), mm, flush=True)
        if gain > 0:
            print("COUNTEREXAMPLE add IDs", add.tolist(), "drop IDs", drop.tolist(), flush=True)
print("verified flow digest", digest.hexdigest())
```
