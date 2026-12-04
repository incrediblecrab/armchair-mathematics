```python
from math import comb
from functools import cache
from itertools import combinations_with_replacement, product
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

@cache
def L(m, h):
    return sum(comb(m, i) for i in range(min(m, h) + 1))

def twins(E, weights):
    _, reps, ids = np.unique(np.packbits(E, axis=1), axis=0,
                             return_index=True, return_inverse=True)
    ids = ids.reshape(-1)
    totals = np.zeros(len(reps), dtype=np.int64)
    np.add.at(totals, ids, weights)
    return reps, ids, totals

def search(n, p, q):
    k, e = divmod(n-p-q, 2)
    assert e == 1 and n <= 29  # All flow capacities fit signed 32-bit.
    sizes = {p+2*j: 2*L(p+2*j, j)*L(q+2*(k-j), k-j) for j in range(k+1)}
    B = max(sizes.values())
    counts = np.zeros(4, dtype=np.int64)
    largest_trade = None

    for d, f in combinations_with_replacement(sizes, 2):
        for s, t in product(range(2), repeat=2):
            for h in range(d-t+1):
                l = f-d+h+t-s
                X = d-h-t
                Y = n-2-X-h-l
                if min(l, Y) < 0:
                    continue
                # Actual one-counts in (++), (--), (+-), (-+),
                # (P-free, Q role s), (P role t, Q-free); 1 denotes +.
                cells = (X, Y, h, l, 1, 1)
                z = np.indices(tuple(m+1 for m in cells), dtype=np.int8).reshape(6, -1)
                x, y, u, v, a, b = z
                P = ((x+u+t*b >= (d+p)//2) &
                     (Y-y+l-v+(1-t)*(1-b) >= (n-1-d+q)//2))
                Q = ((x+v+s*a >= (f+p)//2) &
                     (Y-y+h-u+(1-s)*(1-a) >= (n-1-f+q)//2))
                w = np.ones(z.shape[1], dtype=np.int64)
                for m, row in zip(cells[:4], z[:4]):
                    w *= np.array([comb(m,i) for i in range(m+1)], dtype=np.int64)[row]
                assert int(w[P].sum()) == sizes[d] and int(w[Q].sum()) == sizes[f]
                common = int(w[P & Q].sum())
                A, D = z[:, P & ~Q].T, z[:, Q & ~P].T
                baseline = max(sizes[d], sizes[f])
                opt = baseline
                if len(A) and len(D):
                    I = np.zeros((len(A),len(D)), dtype=np.int8)
                    O = np.zeros_like(I)
                    for j, m in enumerate(cells):
                        delta = A[:,j,None] + D[:,j] - m
                        I += np.maximum(delta, 0)
                        O += np.maximum(-delta, 0)
                    E = (I < p) | (O < q)
                    lr, li, lw = twins(E, w[P & ~Q])
                    rr, ri, rw = twins(E.T, w[Q & ~P])
                    ii, jj = np.nonzero(E[np.ix_(lr,rr)])
                    off = len(lw)
                    source, sink = off+len(rw), off+len(rw)+1
                    G = coo_matrix((
                        np.r_[lw, np.full(len(ii),(1<<n)+1,dtype=np.int64), rw],
                        (np.r_[np.full(off,source), ii, off+np.arange(len(rw))],
                         np.r_[np.arange(off), off+jj, np.full(len(rw),sink)])),
                        shape=(sink+1,sink+1)).tocsr()
                    flow = maximum_flow(G, source, sink)
                    cut = int(flow.flow_value)
                    opt = sizes[d]+sizes[f]-common-cut
                    assert opt >= baseline
                    if opt > B:
                        residual = G-flow.flow
                        residual.eliminate_zeros()
                        S = np.zeros(sink+1, dtype=bool)
                        S[breadth_first_order(residual,source,return_predecessors=False)] = True
                        ka, kd = S[li], ~S[off+ri]
                        assert not E[np.ix_(ka,kd)].any()
                        assert common+int(w[P & ~Q][ka].sum()+w[Q & ~P][kd].sum()) == opt
                        print("WIN", (n,p,q,d,f,h,l,s,t), "cells", cells,
                              "common,cut,opt,B", (common,cut,opt,B),
                              "retain common plus left and right exclusive profiles",
                              A[ka].tolist(), D[kd].tolist(), flush=True)
                        raise SystemExit
                counts += (1, int(opt>baseline), int(opt==B), int(baseline==B))
                if opt>baseline and (largest_trade is None or opt-baseline>largest_trade[0]):
                    largest_trade = (opt-baseline, opt, B, (n,p,q,d,f,h,l,s,t))
    return counts, largest_trade

start = monotonic()
grand = np.zeros(4, dtype=np.int64)
print("columns: geometries, improved larger input, attained B, an input attained B", flush=True)
# At n=23 exhaust all p,q>=2 up to complementation with odd slack,
# every admissible dimension pair, and every placement with distinct free bits.
for p in range(2, 12):
    subtotal = np.zeros(4, dtype=np.int64)
    for q in range(p, 23-p, 2):
        counts, trade = search(23,p,q)
        subtotal += counts
        if trade:
            print("largest positive trade for (23,p,q):", trade, flush=True)
    grand += subtotal
    print("n=23 p=",p,"subtotal",subtotal.tolist(),"cumulative",grand.tolist(),flush=True)

for n,p,q in ((27,8,8),(27,4,4),(29,3,9)):
    if monotonic()-start > 225:
        break
    counts,trade = search(n,p,q)
    print("all sizes and placements", (n,p,q), counts.tolist(), "largest positive trade",trade,flush=True)
```
