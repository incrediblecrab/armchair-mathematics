```python
from math import comb
from itertools import product
from functools import cache
import numpy as np
import networkx as nx

@cache
def L(m, h):
    return sum(comb(m, i) for i in range(min(m, h) + 1))

def benchmark(n, p, q):
    k, e = divmod(n - p - q, 2)
    sizes = [2**e * L(p+2*j, j) * L(q+2*(k-j), k-j) for j in range(k+1)]
    return max(sizes), [j for j, s in enumerate(sizes) if s == max(sizes)]

def levels(m, threshold, r):
    # All union members have count >= threshold-r. At threshold+r the
    # favored common count already suffices and the opposite minimum is zero.
    hi = min(m, threshold+r)
    return [(v, comb(m, v) if v < hi else L(m, m-v))
            for v in range(max(0, threshold-r), hi+1)]

def trial(p, q, X, Y, r, details=False):
    assert X >= p and Y >= q and (X-p)%2 == (Y-q)%2 == 0 and r >= 1
    n = X+Y+2*r+1
    A, C, m = (X+p)//2, (Y+q)//2, 2*r-1
    left, right, common = [], [], 0
    # Profile (x,y,a,b,c): X ones, Y omissions, the two distinct free
    # bits, and the number of ones on the other 2r-1 coordinates.
    for (x, wx), (y, wy), a, b, c in product(
            levels(X,A,r), levels(Y,C,r), range(2), range(2), range(m+1)):
        P = x+b+c >= A+r and y >= C
        Q = x >= A and y+(1-a)+(m-c) >= C+r
        w = wx*wy*comb(m,c)
        if P and Q:
            common += w
        elif P or Q:
            (left if P else right).append(((x,y,a,b,c),w))

    pl = common + sum(w for _, w in left)
    qr = common + sum(w for _, w in right)
    assert pl == 2*L(X+2*r,(X-p)//2+r)*L(Y,(Y-q)//2)
    assert qr == 2*L(X,(X-p)//2)*L(Y+2*r,(Y-q)//2+r)
    U = pl+qr-common
    X2,Y2,a2,b2,c2 = np.array([v for v,_ in right], dtype=int).T
    E = np.empty((len(left),len(right)), dtype=bool)
    for i, ((x,y,a,b,c),_) in enumerate(left):
        I = (np.maximum(0,x+X2-X) + np.maximum(0,Y-y-Y2)
             + a*a2+b*b2+np.maximum(0,c+c2-m))
        O = (np.maximum(0,X-x-X2) + np.maximum(0,y+Y2-Y)
             + (1-a)*(1-a2)+(1-b)*(1-b2)+np.maximum(0,m-c-c2))
        E[i] = (I < p) | (O < q)

    def twins(rows, profiles):
        _, reps, ids = np.unique(np.packbits(rows, axis=1), axis=0,
                                 return_index=True, return_inverse=True)
        ids = ids.reshape(-1).tolist()
        weights = [0]*len(reps)
        for t, (_,w) in zip(ids, profiles):
            weights[t] += w
        return reps, ids, weights

    li, lc, lw = twins(E, left)
    ri, rc, rw = twins(E.T, right)
    N = len(lw)
    G = nx.DiGraph()
    G.add_weighted_edges_from(((-1,i,w) for i,w in enumerate(lw)), weight="capacity")
    G.add_weighted_edges_from(((N+j,-2,w) for j,w in enumerate(rw)), weight="capacity")
    edges = np.argwhere(E[np.ix_(li,ri)]).tolist()
    G.add_weighted_edges_from(((i,N+j,2**n+1) for i,j in edges), weight="capacity")
    cut,(S,T) = nx.minimum_cut(G,-1,-2)
    kl = [i for i,t in enumerate(lc) if t in S]
    kr = [j for j,t in enumerate(rc) if N+t in T]
    assert not E[np.ix_(kl,kr)].any()
    best = common + sum(left[i][1] for i in kl) + sum(right[j][1] for j in kr)
    B, js = benchmark(n,p,q)
    assert best == U-cut and best >= max(pl,qr)
    print(f"{n=} {p=} {q=} X={X} Y={Y} {r=} "
          f"B={B} best={best} gain_over_inputs={best-max(pl,qr)} excess_over_B={best-B}",
          flush=True)
    if details or best > B:
        print(dict(P=pl,Q=qr,intersection=common,union=U,mincut=cut,
                   maximizing_j=js,exclusive_profile_counts=(len(left),len(right)),
                   conflict_edges=int(E.sum()),twin_counts=(N,len(rw)),twin_edges=len(edges)),
              flush=True)
    if best > B:
        print("Keep all common profiles and these exclusive profiles:",
              [left[i][0] for i in kl], [right[j][0] for j in kr], flush=True)

trial(8,8,32,32,1,True)
for r in (3,5):
    trial(8,8,33-r,33-r,r)
for X,Y in ((30,34),(28,36),(24,40)):
    trial(8,8,X,Y,1)
for p,q,X,Y in ((2,2,32,32),(4,4,32,32),(12,12,32,32),
                  (4,8,22,32),(4,12,22,42),(3,9,17,37)):
    trial(p,q,X,Y,1)
```
