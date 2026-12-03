```python
from itertools import combinations
from math import comb
from collections import Counter
import numpy as np

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def experiment(s,Q):
    m = s//2
    labels = [(x,y) for x in range(m+1) for y in range(m+1-x)]
    paths = [[(t & ((1 << r)-1)).bit_count() for r in range(s+1)] for t in range(1 << s)]
    def ok(a,b):
        x,t,y = a
        X,u,Y = b
        need = max(x+X,t.bit_count()+u.bit_count()+y+Y-s)
        return any(v+w-r >= need for r,(v,w) in enumerate(zip(paths[t],paths[u])))
    V = [(x,t,y) for x,y in labels for t in range(1 << s) if ok((x,t,y),(x,t,y))]
    N = [1 << i for i in range(len(V))]
    for i,j in combinations(range(len(V)),2):
        a,b = V[i],V[j]
        if a[0]+a[2] == b[0]+b[2] == m:
            continue
        if ok(a,b):
            N[i] |= 1 << j
            N[j] |= 1 << i
    groups = {}
    for i,nb in enumerate(N):
        groups.setdefault(nb,[]).append(i)
    G = list(groups.values())
    A = [sum(1 << j for j,g in enumerate(G) if i!=j and N[h[0]] & (1 << g[0]))
         for i,h in enumerate(G)]
    units = [sum(1 << (8*labels.index((V[k][0],V[k][2]))) for k in g) for g in G]
    full = (1 << len(G))-1
    univ = sum(1 << i for i,a in enumerate(A) if a | 1 << i == full)
    hist = set()
    def bk(P,X,vec):
        if not P:
            if not X:
                hist.add(vec)
            return
        pivot = max(bits(P|X),key=lambda i:(P&A[i]).bit_count())
        for i in bits(P & ~A[pivot]):
            bk(P&A[i],X&A[i],vec+units[i])
            P ^= 1 << i
            X |= 1 << i
    bk(full^univ,0,sum(units[i] for i in bits(univ)))
    H = np.array([list(row.to_bytes(len(labels),'little')) for row in sorted(hist)],dtype=np.int64)
    def w(p,q):
        return [comb(p,x)*comb(q,y) for x,y in labels]
    # The canonical product with one of its two top traces deleted.
    R = np.zeros((m+1,len(labels)),dtype=np.int64)
    counts = Counter((x,y) for x,t,y in V if x+y<m)
    for i in range(m+1):
        for x,t,y in V:
            if x+2*i-paths[t][2*i] > i or y+t.bit_count()-paths[t][2*i+1] > m-i:
                continue
            if (x,y,t) == (i,m-i,(1 << (2*i))-1):
                continue
            R[i,labels.index((x,y))] += 1
        assert any(np.all(H == R[i],axis=1)) or any(np.all(H >= R[i],axis=1))
    print("s",s,"labels",labels,"one-top-deleted product vectors",R.tolist())

    # Test coefficientwise polynomial dominance on the entire cone p=2+a,q=2+a+b.
    # Columns are forward differences at (a,b)=(0,0), i.e. coefficients in
    # the nonnegative basis binom(a,i)*binom(b,j). Total degree is at most m.
    D = np.array([[sum((-1)**(i-u+j-v)*comb(i,u)*comb(j,v)*w(2+u,2+u+v)[k]
                       for u in range(i+1) for v in range(j+1))
                   for i,j in labels] for k in range(len(labels))],dtype=np.int64)
    Z,B = H@D,R@D
    dominated = np.zeros(len(H),dtype=bool)
    for candidate in B:
        dominated |= np.all(Z <= candidate,axis=1)
    print("individually dominated throughout p<=q:",int(dominated.sum()),"of",len(H))
    Z = Z[~dominated]
    if len(Z):
        front = []
        for v in sorted(Z.tolist(),key=sum,reverse=True):
            if not any(all(x<=y for x,y in zip(v,f)) for f in front):
                front.append(v)
        print("undominated maximal Newton vectors",len(front),"first four",front[:4])

    def half(p,i):
        return sum(comb(p+2*i,j) for j in range(i+1))
    residual = mismatches = 0
    worst = None
    distribution = Counter()
    pending = []
    def evaluate():
        nonlocal mismatches,worst
        if not pending:
            return
        W = np.array([v[2] for v in pending],dtype=np.int64).T
        assert len(V)*int(W.max()) < 2**63
        graphbest = (H@W).max(axis=0)
        canon = R@W
        for j,(p,q,weights,M) in enumerate(pending):
            best,rb = int(graphbest[j]),int(canon[:,j].max())
            if best != rb:
                mismatches += 1
                info = (best-rb,p,q,best,rb,M)
                worst = info if worst is None else max(worst,info)
            distribution[tuple(np.flatnonzero(canon[:,j]==rb).tolist())] += 1
        pending.clear()
    for q in range(2,Q):
        for p in range(2,q+1):
            weights = w(p,q)
            M = max(2*half(p,i)*half(q,m-i) for i in range(m+1))
            L = sum(counts[lab]*ww for lab,ww in zip(labels,weights))
            if 2*L > M:
                residual += 1
                pending.append((p,q,weights,M))
                if len(pending)==64:
                    evaluate()
    evaluate()
    print("residual",residual,"optimum unequal to best one-top-deleted product",mismatches,
          "largest excess",worst,"winning split multiplicities",sorted(distribution.items()))

for s,Q in ((5,41),(7,177)):
    experiment(s,Q)
```
