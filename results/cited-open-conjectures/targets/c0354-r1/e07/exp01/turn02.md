```python
from math import comb
from time import monotonic
import numpy as np
import networkx as nx

P = 2470802868028531
cuts = np.arange(27, 34, dtype=np.int16)
prod, pool = [], []
for a in range(28):
    for z in range(64):
        h = [a]
        for j in range(6):
            h.append(h[-1] + ((z >> j) & 1))
        for b in range(30):
            r = h[-1] + b
            d = max(21, r-10) - h[3]
            row = (a,z,b,r,tuple(h),comb(27,a)*comb(29,b))
            if d <= 0:
                prod.append(row)
            elif d <= 2 and max(2*x-int(k) for x,k in zip(h,cuts)) >= max(12,2*r-50):
                pool.append(row)

def arrays(rows):
    return (np.array([t[4] for t in rows],np.int16),
            np.array([t[3] for t in rows],np.int16),
            np.array([t[5] for t in rows],np.int64))

def fails(H,r,J,s):
    t = np.maximum(12,r[:,None]+s-50)
    ok = np.zeros(t.shape,bool)
    for j,k in enumerate(cuts):
        ok |= H[:,None,j]+J[:,j]-k >= t
    return ~ok

def ids(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def bits(idx):
    return sum(1 << int(i) for i in idx)

J,s,v = arrays(prod)
assert int(v.sum()) == P

def run(lo,hi,seconds):
    start = monotonic()
    rows = [t for t in pool if lo<=t[3]<=hi]
    H,r,w = arrays(rows)
    n = len(rows)
    bad = fails(H,r,H,r)
    assert not bad.diagonal().any()
    B = [bits(np.flatnonzero(row)) for row in bad]
    full = (1<<n)-1

    # Each column is one deletion signature with its exact multiplicity.
    pat,inv = np.unique(np.packbits(fails(H,r,J,s).T,axis=1),axis=0,return_inverse=True)
    wt = np.zeros(len(pat),dtype=np.int64)
    np.add.at(wt,inv.ravel(),v)
    F = np.unpackbits(pat,axis=1,count=n).T.astype(bool)
    use = F.any(axis=0)
    F,wt = F[:,use],wt[use]
    Q = [np.flatnonzero(f).tolist() for f in F]
    w,wt = list(map(int,w)),list(map(int,wt))
    inf = sum(w)+1
    print("ranks",lo,hi,"seeds",n,"outsider weight",sum(w),
          "signatures",len(wt),"conflicts",int(bad.sum())//2,flush=True)

    def relax(A):
        active = list(ids(A))
        D = nx.DiGraph()
        D.add_nodes_from((-1,-2))
        D.add_weighted_edges_from(((n+j,-2,x) for j,x in enumerate(wt)),weight="capacity")
        for i in active:
            D.add_edge(-1,i,capacity=w[i])
            D.add_weighted_edges_from(((i,n+j,inf) for j in Q[i]),weight="capacity")
        flow,(U,_) = nx.minimum_cut(D,-1,-2,flow_func=nx.algorithms.flow.preflow_push)
        return sum(w[i] for i in active)-flow, bits(i for i in active if i in U)

    # Every compatible subset of A avoids one side of any complete
    # bipartite conflict. Choose such a split inside the deficient cut.
    def split(A,S):
        active = list(ids(A))
        pivots = sorted((i for i in ids(S) if B[i]&S),
                        key=lambda i:(B[i]&S).bit_count(),reverse=True)
        if not pivots:
            return None
        heads = list(dict.fromkeys([B[i]&S for i in pivots]))
        if len(heads)>20:
            heads = heads[:10]+heads[10::max(1,(len(heads)-10)//10)][:10]
        trials = set(heads)
        trials.update(y&t for j,y in enumerate(heads) for t in heads[:j] if y&t)
        best = None
        for y in sorted(trials):
            X = bits(i for i in active if B[i]&y==y)
            if not X&S:
                continue
            Y = A
            for i in ids(X):
                Y &= B[i]
            u,t = (X&S).bit_count(),(Y&S).bit_count()
            key = (min(u,t),u*t,min(X.bit_count(),Y.bit_count()))
            if best is None or key>best[0]:
                best = (key,X,Y)
        assert best is not None
        return best[1:]

    stack = [full]
    closed = []
    calls = leaves = branches = reused = 0
    best = 0
    while stack and monotonic()-start < seconds:
        A = stack.pop()
        if any(A & ~T == 0 for T in closed):
            reused += 1
            continue
        ub,S = relax(A)
        calls += 1
        if calls==1:
            print("root upper bound",ub,"deficient nodes",S.bit_count(),flush=True)
        if ub<=best:
            closed.append(A)
            leaves += 1
            continue
        sides = split(A,S)
        if sides is None:
            chosen = list(ids(S))
            add = sum(w[i] for i in chosen)
            loss = sum(wt[j] for j in set().union(*(set(Q[i]) for i in chosen)))
            assert add-loss==ub
            # Close the chosen profiles upward to obtain the prescribed cones.
            dominated = np.zeros(n,bool)
            for i in chosen:
                dominated |= (r==r[i]) & (H>=H[i]).all(axis=1)
            assert not bad[np.ix_(dominated,dominated)].any()
            gain = sum(w[i] for i in np.flatnonzero(dominated))
            minimal = [i for i in chosen if not any(j!=i and r[i]==r[j]
                       and np.all(H[i]>=H[j]) for j in chosen)]
            print("POSITIVE",gain,loss,P+gain-loss,"seeds",[rows[i][:3] for i in minimal],flush=True)
            return
        X,Y = sides
        stack.extend((A & ~X,A & ~Y))
        branches += 1
    print("certified maximum net" if not stack else "unfinished; incumbent net",
          best,"flows",calls,"zero-bound leaves",leaves,"biclique splits",branches,
          "reused leaves",reused,"pending",len(stack),flush=True)

run(29,33,90)
run(0,62,165)
```
