```python
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

def audit(m, F, a, b, delta, sign, choices):
    n = 7*m
    L = (0, 1, 3)
    D = [z for z in range(n) if z % m in F or
         (z % m == a and z % 7 in L) or (z % m == b and (delta-z) % 7 in L)]
    # Independent mask count over the whole ground set, not just one translate.
    weights = {(1 << n)-1: 1}
    for x in range(n):
        singleton = sum(1 << ((x-z) % n) for z in D)
        nxt = weights.copy()
        for P,w in weights.items():
            Q = P & singleton
            if Q:
                nxt[Q] = nxt.get(Q, 0) + w
        weights = nxt
    star = sorted(P for P in weights if P & 1)
    assert star[0] == 1 and sum(weights[P] for P in star) == 1 << len(D)
    assert sum(P.bit_count()*w for P,w in weights.items()) == n*(1 << len(D))

    crt = {(k % 7, k % m): k for k in range(n)}
    witnesses = []
    for i,c in enumerate(choices):
        if m == 5:
            h = c//2
            pts = [(i,h)] if c%2 == 0 else [(i,h),((i+1)%7,h),(i,h+1)]
        else:
            pts = [(i,c+j) for j in (0,3,6)]
        witnesses.append(sum(1 << crt[p] for p in pts))
    lines = [sum(1 << ((i+sign*j)%7) for j in L) for i in range(7)]
    def admitted(P):
        active = sum(1 << i for i,Z in enumerate(witnesses)
                     if 2*(P & Z).bit_count() > Z.bit_count())
        return any(active & T == T for T in lines)
    outsiders = sorted(P for P in weights if not P & 1 and admitted(P))
    W = sum(weights[P] for P in outsiders)

    # Full conflict graph: source -> outsiders -> disjoint star masks -> sink.
    A, B = len(outsiders), len(star)
    sink = A+B+1
    svec = np.array(star, dtype=np.uint64)
    dest = [np.flatnonzero((svec & np.uint64(P)) == 0).astype(np.int32) + (A+1)
            for P in outsiders]
    e = sum(map(len, dest))
    indptr = np.cumsum([0, A, *map(len, dest), *([1]*B), 0], dtype=np.int32)
    indices = np.concatenate([np.arange(1,A+1,dtype=np.int32), *dest,
                              np.full(B,sink,dtype=np.int32)])
    caps = np.concatenate([np.array([weights[P] for P in outsiders],dtype=np.int32),
                           np.full(e,W+1,dtype=np.int32),
                           np.array([weights[P] for P in star],dtype=np.int32)])
    graph = csr_matrix((caps,indices,indptr),shape=(sink+1,sink+1))
    flow = maximum_flow(graph,0,sink)
    assert flow.flow_value == W and weights[1] > W
    assert np.array_equal(flow.flow[0,1:A+1].toarray().ravel(), caps[:A])
    print("m,F,a,b,delta,sign,choices", (m,F,a,b,delta,sign,choices),
          "outsider/star mask nodes", (A,B), "disjoint-mask edges", e,
          "W", W, "cut", int(flow.flow_value), "private", weights[1],
          "pool optimum", (1 << len(D))+W-int(flow.flow_value), flush=True)

audit(5,(0,1),2,4,0,-1,(2,)*7)
audit(5,(0,1),2,4,0,1,(0,0,3,0,1,0,3))
audit(9,(0,1,3),4,6,0,1,(2,)*7)
audit(9,(0,1,3),2,8,1,1,(2,2,1,2,1,1,0))
audit(9,(0,3,6),1,4,0,1,(2,2,0,2,0,0,0))
```
