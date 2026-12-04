```python
from itertools import combinations, product
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from pysat.solvers import Minicard

def tile(sizes, rows):
    blocks = np.split(np.arange(sum(sizes)), np.cumsum(sizes)[:-1])
    rel = [np.array([[(m >> j) & 1 for j in range(len(blocks[i+1]))]
                     for m in r], dtype=bool) for i,r in enumerate(rows)]
    prod = rel[0]
    for r in rel[1:]:
        prod = prod @ r
    B = np.zeros((sum(sizes), sum(sizes)), bool)
    for i,j in combinations(range(len(blocks)),2):
        B[np.ix_(blocks[i],blocks[j])] = (
            rel[i] if j == i+1 else ~prod if (i,j)==(0,len(blocks)-1) else True)
    return B | B.T, blocks

def orders(B, blocks, b):
    out = {}
    for q,g in enumerate(blocks):
        groups = {}
        for v in g:
            groups.setdefault(B[v].tobytes(), []).append(int(v))
        groups = list(groups.values())
        middle = [[int(v) for v in blocks[(q+h)%len(blocks)]]
                  for h in range(1,len(blocks))]
        for t in product(*(range(1+len(s)) for s in groups)):
            if not any(t):
                continue
            front = [v for s,k in zip(groups,t) for v in s[:k]]
            back = [v for s,k in zip(groups,t) for v in s[k:]]
            for d in (1,-1):
                pieces = ([front]+middle+[back])[::d]
                pieces = [s[::d] for s in pieces if s]
                p = sum(pieces,[])
                A = B[np.ix_(p,p)]
                if A.tobytes() in out:
                    continue
                groups2 = []
                for s in pieces:
                    local = {}
                    for v in s:
                        local.setdefault(B[v].tobytes(),[]).append(v)
                    groups2.extend(local.values())
                ix = [s[0] for s in groups2]
                weights = [len(s) for s in groups2]
                U = np.triu(B[np.ix_(ix,ix)],1)
                H = [np.eye(len(ix),dtype=bool)]
                for _ in range(b-2):
                    H.append(H[-1] @ U)
                # A path uses at most one vertex per red piece.
                assert not ((H[-1] @ U) & U).any()
                out[A.tobytes()] = (H,weights,(q,t,d))
    return list(out.values())

def density(o1,o2,b,need):
    A,wa,_ = o1
    D,wd,_ = o2
    G = np.kron(A[0],D[b-2].T)
    for h in range(1,b-1):
        G |= np.kron(A[h],D[b-2-h].T)
    G |= G.T.copy()
    assert not G.diagonal().any()
    w = np.outer(wa,wd).ravel().tolist()

    # For MAXIMUM DENSITY ONLY, a homogeneous matrix is WLOG. In each
    # row group clone a bluest row. Positive-length internal paths never
    # join two vertices of that group, and singleton constraints are local
    # to one row. Then clone column groups in the same manner.
    # This argument does NOT preserve red avoidance.
    N = len(w)
    hard = [[-int(i)-1,-int(j)-1] for i,j in zip(*np.triu(G,1).nonzero())]
    with Minicard(bootstrap_with=hard) as s:
        fresh = N
        counted = []
        for v,weight in enumerate(w,1):
            counted.append(-v)
            for _ in range(weight-1):
                fresh += 1
                # A counted blue copy can be true only if its group is blue.
                s.add_clause([-fresh,v])
                counted.append(-fresh)
        s.add_atmost(counted,len(counted)-need)
        s.conf_budget(18000)
        ans = s.solve_limited()
        if ans is True:
            M = set(s.get_model())
            blue = np.array([v in M for v in range(1,N+1)])
            assert not G[np.ix_(blue,blue)].any()
            total = sum(k for k,on in zip(w,blue) if on)
            assert total>=need
            rows = blue.reshape(len(wa),len(wd))
            masks = [sum(1<<int(j) for j in np.flatnonzero(row)) for row in rows]
            return 'yes', (total,wa,wd,masks)
        return ('no' if ans is False else 'budget'), None

for sizes,rows,a,b in [
    ([7,5,7],[[0,31,31,0,31,0,31],[85]*5],12,4),
    ([5]*4,[[16,31,16,31,31],[30,30,24,26,0],[31,13,13,13,13]],10,5)
]:
    B,blocks=tile(sizes,rows)
    O=orders(B,blocks,b)
    n=len(B)
    K=comb(2*n-a+2,2)-int(B.sum())
    # First test original tile, then the pairs with the weakest bounds
    # last turn. Sample across the rest rather than spending all time
    # on variations of the same cut.
    i0=next(i for i,o in enumerate(O) if o[2]==(0,tuple(o[1][:0]),1)) if False else next(
        i for i,(H,w,(q,t,d)) in enumerate(O) if q==0 and sum(t)==sizes[0] and d==1)
    t0=(3,0) if n==19 else (2,0)
    i1=next(i for i,o in enumerate(O) if o[2]==(0,t0,1))
    i2=next(i for i,o in enumerate(O) if o[2]==(0,t0,-1))
    priority=[(i0,i0),tuple(sorted((i1,i2))),(i1,i1)]
    pairs=list(combinations(range(len(O)),2))+[(i,i) for i in range(len(O))]
    np.random.default_rng(470+n).shuffle(pairs)
    pairs=list(dict.fromkeys(priority+pairs))
    deadline=monotonic()+126
    counts=Counter()
    examples=[]
    for z,(i,j) in enumerate(pairs):
        if monotonic()>deadline:
            break
        ans,data=density(O[i],O[j],b,K)
        counts[ans]+=1 if i==j else 2
        if z<3 or (ans=='yes' and not examples):
            print((a,b,2*n),O[i][2],O[j][2],ans,data,flush=True)
        if ans=='yes' and len(examples)<2:
            examples.append((O[i][2],O[j][2],data))
    print("density only",(a,b,2*n),"required",K,"ordered pairs",dict(counts),
          "untested",len(O)**2-sum(counts.values()),"examples",examples,flush=True)
```
