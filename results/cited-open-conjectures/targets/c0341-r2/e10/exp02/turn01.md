```python
from itertools import combinations, product
from collections import Counter
import numpy as np

def edge(u, v):
    return tuple(sorted((u, v)))

C = [sum(1 << i for i in p) for p in combinations(range(5), 2)]
def signature(t):
    return tuple(sorted(sum(((x >> i) & 1) << j for j, x in enumerate(t))
                        for i in range(5)))
R = list({signature(t): t for t in product(C, repeat=3)}.values())
def J(x, y):
    return 2 - (x & y).bit_count()

def cycle_tables(n, E):
    tables = []
    for h in range(3, n + 1):
        for S in combinations(range(n), h):
            adj = {v: [w for w in S if edge(v, w) in E] for v in S}
            if any(len(a) != 2 for a in adj.values()):
                continue
            p = [S[0], adj[S[0]][0]]
            while True:
                w = next(w for w in adj[p[-1]] if w != p[-2])
                if w == p[0]:
                    break
                p.append(w)
            if len(p) != h:
                continue
            ix = [E.index(edge(p[i-1], p[i])) for i in range(h)]
            T = np.empty((3,)*h, dtype=bool)
            for D in product(range(3), repeat=h):
                even, odd = 0, 100
                for d0 in D:
                    a = 2*(d0+1)
                    even, odd = min(even+a, odd+7-a), min(odd+a, even+7-a)
                T[D] = odd >= 7
            tables.append((ix, T))
    return tables

def disk(n):
    B = [(0,1), (0,2), (1,2)]
    missing = [] if n == 4 else [(0,3), (1,4), (2,5)]
    I = [e for e in combinations(range(n),2) if e not in B + missing]
    E = B + I
    CT = cycle_tables(n, E)
    m = len(I)
    shape = (3,)*m
    labels = np.indices(shape, dtype=np.int8).reshape(m,-1)
    # P[r,i] means the inner edge labels i extend boundary orbit r.
    P = []
    for t in R:
        U = np.zeros(shape, dtype=bool)
        for s in product(C, repeat=n-3):
            col = t+s
            U[tuple(J(col[u],col[v]) for u,v in I)] = True
        for axis in range(m):
            V = U.swapaxes(0,axis)
            V[:2] = V[:2] | V[1:]
        P.append(U.ravel())
    total, deficient = 0, 0
    witnesses = {}
    hist = Counter()
    for b in product(range(1,4),repeat=3):
        A = [d-1 for d in b] + list(labels)
        valid = np.ones(labels.shape[1],dtype=bool)
        for ix,T in CT:
            valid &= T[tuple(A[i] for i in ix)]
        ids = np.flatnonzero(valid)
        if not len(ids):
            continue
        compatible = [r for r,t in enumerate(R)
                      if all(d-1 <= J(t[u],t[v]) <= d for d,(u,v) in zip(b,B))]
        masks = np.zeros(len(ids),dtype=np.int32)
        for r in compatible:
            masks |= P[r][ids].astype(np.int32) << r
        full = sum(1 << r for r in compatible)
        total += len(ids)
        deficient += int(np.count_nonzero(masks != full))
        for mask,ii,cnt in zip(*np.unique(masks,return_index=True,return_counts=True)):
            omitted = tuple(signature(R[r]) for r in compatible if not (int(mask)>>r)&1)
            hist[(tuple(sorted(b)),len(omitted))] += int(cnt)
            if omitted and b == tuple(sorted(b)):
                witnesses[(b,omitted)] = tuple(1+int(v) for v in labels[:,ids[ii]])
    print("disk",n,"inner edge order",I,"admissible",total,"proper masks",deficient)
    print("exception histogram",sorted((k,v) for k,v in hist.items() if k[1]))
    for (b,omitted),lab in sorted(witnesses.items()):
        print("boundary",b,"omitted orbit(s) as sorted membership words",omitted,
              "inner labels",lab)

disk(4)
disk(6)
```
