```python
from itertools import product, combinations
from collections import Counter
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def make_tile(sizes, rows):
    blocks = np.split(np.arange(sum(sizes)), np.cumsum(sizes)[:-1])
    rel = [np.array([[(m >> j) & 1 for j in range(len(blocks[i+1]))]
                     for m in r], dtype=bool) for i,r in enumerate(rows)]
    prod = rel[0]
    for r in rel[1:]:
        prod = prod @ r
    B = np.zeros((sum(sizes), sum(sizes)), bool)
    for i,j in combinations(range(len(blocks)), 2):
        v = (rel[i] if j == i+1 else ~prod if (i,j) == (0,len(blocks)-1)
             else True)
        B[np.ix_(blocks[i], blocks[j])] = v
    return B | B.T, blocks

def arc_orders(B, blocks, b):
    # All cuts after arbitrary permutations within each original red clique.
    # Within each unsplit piece, reordering is immaterial to increasing blue
    # paths: such a path can use at most one vertex of that piece.
    orders = {}
    for q,g in enumerate(blocks):
        types = {}
        for v in g:
            types.setdefault(B[v].tobytes(), []).append(int(v))
        groups = list(types.values())
        mid = [int(v) for h in range(1,len(blocks))
               for v in blocks[(q+h) % len(blocks)]]
        for t in product(*(range(len(s)+1) for s in groups)):
            if not any(t):
                continue
            front = [v for s,k in zip(groups,t) for v in s[:k]]
            back  = [v for s,k in zip(groups,t) for v in s[k:]]
            perm = front + mid + back
            for sign in (1,-1):
                p = perm[::sign]
                A = B[np.ix_(p,p)]
                key = A.tobytes()
                if key in orders:
                    continue
                U = np.triu(A,1)
                H = [np.eye(len(A),dtype=bool)]
                for _ in range(b-2):
                    H.append(H[-1] @ U)
                assert not np.any((H[-1] @ U) & U)
                orders[key] = (H,(q,t,sign))
    return list(orders.values())

def triangular_packing(G, need, rng):
    # Each removed clique costs at most one independent vertex. Finish with
    # a matching in the bipartite double cover on the remaining cells.
    keep = np.ones(len(G),bool)
    packed = 0
    for _ in range(100):
        ix = np.flatnonzero(keep)
        if len(ix)<3:
            break
        sub = G[np.ix_(ix,ix)]
        deg = sub.sum(axis=1)
        if deg.max()<2:
            break
        clique = []
        allowed = np.ones(len(ix),bool)
        for k in range(8):
            where = np.flatnonzero(allowed)
            if not len(where):
                break
            if k:
                score = sub[np.ix_(where,where)].sum(axis=1)
            else:
                score = deg[where]
            vs = where[score==score.max()]
            v = int(rng.choice(vs))
            clique.append(ix[v])
            allowed &= sub[v]
        if len(clique)<3:
            break
        assert G[np.ix_(clique,clique)].sum()==len(clique)*(len(clique)-1)
        keep[clique]=False
        packed+=1
    ix = np.flatnonzero(keep)
    return packed + double_bound(G[np.ix_(ix,ix)])

def double_bound(G):
    if not len(G):
        return 0
    m = maximum_bipartite_matching(csr_matrix(G),perm_type="column")
    ix = np.flatnonzero(m>=0)
    assert len(set(m[ix]))==len(ix) and np.all(G[ix,m[ix]])
    # An independent set I has no edges from its left copy to its right
    # copy. Both copies of its complement cover the entire double cover.
    return len(G) - (len(ix)+1)//2

for sizes,rows,a,b in [
    ([7,5,7],[[0,31,31,0,31,0,31],[85]*5],12,4),
    ([5]*4,[[16,31,16,31,31],[30,30,24,26,0],[31,13,13,13,13]],10,5)
]:
    B,blocks=make_tile(sizes,rows)
    n=len(B)
    K=comb(2*n-a+2,2)-int(B.sum())
    orders=arc_orders(B,blocks,b)
    # First use double matching for all pairs, then strengthen only failures.
    rng=np.random.default_rng(4707)
    basic=Counter()
    final=Counter()
    pending=[]
    example=None
    for i,(A,pa) in enumerate(orders):
        for j in range(i,len(orders)):
            D,pd=orders[j]
            G=np.kron(A[0],D[b-2].T)
            for h in range(1,b-1):
                G |= np.kron(A[h],D[b-2-h].T)
            G |= G.T.copy()
            v=double_bound(G)
            w=1 if i==j else 2
            basic[v]+=w
            if v>=K:
                pending.append((i,j,v,w))
            else:
                final[v]+=w
    print((a,b,2*n),"arc representatives",len(orders),"ordered pairs",sum(basic.values()),
          "double-cover bounds",sorted(basic.items()),"need",K,flush=True)
    for i,j,v,w in pending:
        A,pa=orders[i]
        D,pd=orders[j]
        G=np.kron(A[0],D[b-2].T)
        for h in range(1,b-1):
            G |= np.kron(A[h],D[b-2-h].T)
        G |= G.T.copy()
        for _ in range(3):
            v=min(v,triangular_packing(G,K,rng))
            if v<K:
                break
        final[v]+=w
        if v>=K and (example is None or v>example[0]):
            example=(v,pa,pd)
    print("ordered pairs not excluded",sum(w for v,w in final.items() if v>=K),
          "largest certified upper bound",max(final),"unresolved example",example,flush=True)
```
