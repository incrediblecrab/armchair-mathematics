```python
from itertools import permutations, product
from math import gcd
import numpy as np
import sympy as sp

records = [
    (5,6,"0111 1221 3431","0411 1313 2412"),
    (5,6,"0111 1221 3431","0311 1431 2312"),
    (5,6,"0111 1212 3431","0411 1313 2421"),
    (5,6,"0111 1212 3431","0311 1431 2321"),
    (6,6,"0111 1221 3411 4512","0411 1311 1512 2412"),
    (8,8,"0111 1211 2321 4511 5611 6712","0511 1411 1611 2511 2712 3612"),
]

def matrix(n, edges):
    A = np.zeros((n,n),dtype=object)
    for edge in edges.split():
        i,j,a,b = map(int,edge)
        A[i,j],A[j,i] = a,b
    return A

for idx,(n,h,re,be) in enumerate(records):
    G,D = matrix(n,re),matrix(n,be)
    H = (G-D).T
    # Group proportional unordered pairs of column forms. Thus for every x,
    # max(G.T @ x,D.T @ x) = U @ m(x) for one scalar maximum per group.
    keys, group, scales = [],[],[]
    for i in range(n):
        a,b = tuple(G[:,i]),tuple(D[:,i])
        s = gcd(*a,*b)
        key = tuple(sorted((tuple(v//s for v in a),tuple(v//s for v in b))))
        if key not in keys:
            keys.append(key)
        group.append(keys.index(key))
        scales.append(s)
    r = len(keys)
    U = np.zeros((n,r),dtype=object)
    U[np.arange(n),group] = scales
    W = sp.Matrix([[x-y for x,y in zip(a,b)] for a,b in keys])
    print("class",idx,"groups (vertex,scale)",
          [[(i,scales[i]) for i in range(n) if group[i]==j] for j in range(r)],
          "H*U zero:",not (H@U).any(),"independent gap forms:",W.rank(),"/",r,flush=True)
    assert not (H@U).any() and W.rank()==r
    # By bipartiteness, after a half-step the untouched vertices' gaps
    # negate (H times the maxima is zero); the mutated vertices' gaps stay.
    color = {0:0}
    queue = [0]
    for i in queue:
        for j in np.flatnonzero(G[i]+D[i]):
            if j not in color:
                queue.append(j)
                color[j] = 1-color[i]
            assert color[j]!=color[i]
    parts = [[i for i in range(n) if color[i]==p] for p in (0,1)]
    piv = list(W.rref()[1])
    square = W[:,piv]
    lift = square.adjugate()*sp.sign(square.det())
    assert square*lift == abs(square.det())*sp.eye(r)

    # Every generic labeling belongs to exactly one of these sign chambers.
    # Replay full n-by-n linear state maps, not just chamber representatives.
    I = np.eye(n,dtype=object)
    patterns,counts = set(),set()
    for signs in product([-1,1],repeat=r):
        label = np.zeros(n,dtype=object)
        label[piv] = list(map(int,lift*sp.Matrix(signs)))
        X = I.copy()
        gaps = []
        for t in range(2*h):
            row = np.zeros(n,dtype=object)
            for part in parts:
                red,blue = G[:,part].T@X,D[:,part].T@X
                gap = (red-blue)@label
                assert all(gap)
                row[part] = gap
                X[part,:] = np.where((gap>0)[:,None],red,blue)-X[part,:]
            if t:
                assert np.array_equal(row,-gaps[-1])
            gaps.append(row)
        assert np.array_equal(X,I)
        patterns.add(tuple(gaps[0]>0))
        R = tuple(map(int,(np.array(gaps)>0).sum(axis=0)))
        counts.add(R)
        if all(s==1 for s in signs):
            print("  representative",label.tolist(),"black",parts[0],
                  "round 1 gaps",gaps[0].tolist(),"later rows alternate sign",
                  "returned",(X@label).tolist())
    assert len(patterns)==2**r and counts=={(h,)*n}
    print("  all generic chambers:",len(patterns),"red vectors:",counts,
          "full-period state map identity on every chamber",flush=True)
```
