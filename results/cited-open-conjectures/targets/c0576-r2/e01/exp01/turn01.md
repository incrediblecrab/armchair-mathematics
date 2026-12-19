```python
import itertools as it
import numpy as np
from collections import Counter

# Point i has coordinates (i&1, (i>>1)&1, (i>>2)&1).
P = range(8)
L = list(it.combinations(P, 2))
H = [tuple(p for p in P if (p & n).bit_count() % 2 == d)
     for n in range(1, 8) for d in range(2)]
inc = np.array([[set(l) <= set(h) for h in H] for l in L], dtype=np.int64)
assert (inc.sum(axis=1) == 3).all()
marked = [L.index(l) for l in [(0, 1), (1, 3), (2, 3)]]
dims = 1 + len(L) + len(H)

def seed(kind, s):
    c = np.zeros(28, dtype=np.int64)
    if kind == "path":
        c[marked] = s
        hits = inc[marked].sum(axis=0)
        b = s * np.minimum(2, hits)
        a = 2*s+1
    else:
        b = np.array([s if j in (0, 1, 2) else 0 for j in range(14)])
        a = 2*s
    return np.r_[a, c, b]

def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

def invariants(X):
    a, c, b = X[:, 0], X[:, 1:29], X[:, 29:]
    h = a[:, None] - b @ inc.T + 2*c
    Q = C3(a-1)-C3(b).sum(1)-((h-1)*C2(c)).sum(1)+2*C3(c).sum(1)
    V = a**3-(b**3).sum(1)-3*(h*c*c).sum(1)+2*(c**3).sum(1)
    return Q, V, h

# Exact necessary inequalities from [p,H], [empty,E], and [p,E].
rows = []
def inequality(pos, neg):
    row = np.zeros(dims, dtype=np.int64)
    for i in pos: row[i] += 1
    for i in neg: row[i] -= 1
    rows.append(row)
for j,h in enumerate(H):
    for p in h:
        inequality([29+j], [1+i for i,l in enumerate(L) if p in l and inc[i,j]])
flats = list(map(set, L+H))
for i,j in it.combinations(range(len(flats)), 2):
    if not flats[i] & flats[j]:
        inequality([0], [1+i, 1+j])
for i,l in enumerate(L):
    for j,h in enumerate(H):
        if len(set(l) & set(h)) == 1:
            inequality([0], [1+i, 29+j])
rows = np.unique(rows, axis=0).T

# Exhaust every integral perturbation of L1 norm at most three, without duplicates.
def offsets():
    yield np.zeros((1, dims), dtype=np.int64)
    for k in (1,2,3):
        ix = np.array(list(it.combinations(range(dims), k)))
        for mag in it.product(range(1,4), repeat=k):
            if sum(mag)>3: continue
            for sign in it.product((-1,1), repeat=k):
                for block in np.array_split(ix, (len(ix)+2047)//2048):
                    out = np.zeros((len(block), dims), dtype=np.int64)
                    out[np.arange(len(block))[:,None], block] = np.multiply(mag, sign)
                    yield out

centers = [(kind,s,seed(kind,s)) for kind,ss in
           [('path',(1,2,3,4,8,16)), ('planes',(1,2,3,4,8))] for s in ss]
stats = [Counter() for _ in centers]
examples = [[] for _ in centers]
for delta in offsets():
    for i,(_,_,base) in enumerate(centers):
        X = base + delta
        st = stats[i]
        st['tested'] += len(X)
        X = X[(X >= 0).all(1)]
        Q,V,h = invariants(X)
        ix = (V>0)&(Q<0)
        st['negative_big_volume'] += int(ix.sum())
        ix &= (h>=0).all(1)
        X = X[ix]
        if len(X):
            X = X[(X @ rows >= 0).all(1)]
        st['unexcluded'] += len(X)
        for x in X[:max(0,3-len(examples[i]))]:
            q,v,_ = invariants(x[None,:])
            examples[i].append((int(q[0]),int(v[0]),[(int(j),int(x[j]-base[j]))
                                                     for j in np.flatnonzero(x!=base)]))
print("kind,s,seed(Q,V),tested,nonnegative_weights_with_Q<0<V,unexcluded,examples")
for (kind,s,base),st,ex in zip(centers,stats,examples):
    q,v,_ = invariants(base[None,:])
    if kind == 'path': assert (q[0],v[0]) == (0,3*s*s+6*s+1)
    print(kind,s,(int(q[0]),int(v[0])),st['tested'],st['negative_big_volume'],
          st['unexcluded'],ex)
```
