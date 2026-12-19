```python
from itertools import product, combinations
from math import comb, prod
import numpy as np

def build():
    c = (4,2,2,2,2,24)
    pairs = list(combinations(range(1,5), 2))
    V, w, masks = [], [], []
    for x in product(*(range(k+1) for k in c[:-1]), range(12)):
        mask = 0
        for b,(i,j) in enumerate(pairs):
            left = x[0]+x[i]+x[j]
            if left >= 5 and sum(x)-left <= 11:
                mask |= 1<<b
        if mask:
            V.append(x)
            w.append(prod(comb(k,v) for k,v in zip(c,x)))
            masks.append(mask)
    w = np.array(w, dtype=np.int64)
    masks = np.array(masks)
    print("union: orbits, weight; A: orbits, weight",
          len(V),sum(map(int,w)),int(sum(masks%2)),int(w[masks%2==1].sum()))
    X = np.array(V, dtype=np.int8)
    C = np.zeros((len(V),len(V)),dtype=bool)
    for i,x in enumerate(X):
        d = X+x-np.array(c,dtype=np.int8)
        C[i] = (d.clip(0).sum(axis=1)<2) | ((-d).clip(0).sum(axis=1)<6)
    assert not C.diagonal().any()
    A = (masks%2==1)
    costs = C[~A][:,A] @ w[A]
    gain = w[~A]-costs
    k = int(gain.argmax())
    print("best singleton insertion (vector, added, deleted, gain):",
          X[~A][k].tolist(),int(w[~A][k]),int(costs[k]),int(gain[k]))

    # Polarize under transpositions of two labeled pairs: larger count earlier.
    # Both minimum common ones and minimum common zeros are sums of convex
    # functions of x_i+y_i, hence aligning the two larger counts is safer.
    # For each swapped pair of profiles retain both if both were present;
    # if just one was present retain the aligned representative. This preserves
    # compatibility, weight, and the six-product union. Iterate to stability.
    idx = {x:i for i,x in enumerate(V)}
    order = sorted(range(len(V)),key=lambda i:sum(j*V[i][j] for j in range(1,5)))
    steps = [[] for _ in V]
    for k,x in enumerate(V):
        for i,j in pairs:
            if x[i]<x[j]:
                y=list(x)
                y[i],y[j]=y[j],y[i]
                steps[k].append(idx[tuple(y)])
    def close_rows(D):
        for k in order:
            for j in steps[k]:
                D[k] |= D[j]
    close_rows(C)
    C = C.T.copy()
    close_rows(C)
    keep = ~C.diagonal()
    assert keep[A].all()
    V = [x for x,b in zip(V,keep) if b]
    C = C[keep][:,keep]
    w,A = w[keep],A[keep]
    print("after polarization self-test: orbits, conflict edges",len(V),int(C.sum())//2)
    _, rep, inv = np.unique(np.packbits(C,axis=1),axis=0,return_index=True,return_inverse=True)
    inv = inv.ravel()
    W = np.zeros(len(rep), dtype=np.int64)
    np.add.at(W,inv,w)
    D = C[rep][:,rep]
    assert np.array_equal(D,D.T)
    print("distinct open neighborhoods, edges, isolated weight",
          len(rep),int(D.sum())//2,int(W[D.sum(axis=1)==0].sum()))
    print("A weight after saturating twins",int(W[np.unique(inv[A])].sum()))
    return V,w,A,inv,D,W

V,w,A,inv,D,W = build()
```

