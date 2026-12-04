```python
from itertools import permutations, product, combinations
from collections import Counter
import importlib.util
import numpy as np

print("symbolic solver availability:",
      {m: importlib.util.find_spec(m) is not None for m in ("z3","pysmt","ortools")})
perms = list(permutations(range(5)))
def canon(p):
    return min(tuple(s*(x-p[0])%5 for x in p) for s in (-1,1))
first = sorted(set(map(canon,perms)))
blue = np.array([[(a-b)%5 in (0,1,4) for b in range(5)] for a in range(5)])

def score(w):
    # w has one row per order. Starts at a low, not a reflected AP.
    W = w.T.copy()
    n,b = W.shape
    L = np.ones((n,b),np.int16)
    R = L.copy()
    best = L[-1].copy()
    for gap in range(1,n):
        ok = blue[W[:-gap],W[gap:]]
        L,R = (np.maximum(L[:-1], np.where(ok,R[1:]+1,0)),
               np.maximum(R[1:], np.where(ok,L[:-1]+1,0)))
        best = np.maximum(best,L[-1])
    return best

# In the full clique on two consecutive types, insert one outsider at
# rank s (zero-based). This gives an *exact* clique-plus-one test,
# including the unpaired median of the odd path.
def clique_plus_one(word,t):
    for i in range(5):
        e = (i,(i+1)%5)
        C = [v for v in word if v in e]
        s = 0
        for x in word:
            if x in e:
                s += 1
                continue
            if s < t:
                ids = (2*t-1-s,2*t-s) if s else (2*t-1,)
            elif s == t:
                ids = (t,)
            else:
                ids = (2*t-s,2*t-s+1)
            if all(blue[x,C[j]] for j in ids):
                return True
    return False

# Now allow the two run lengths of *each individual type* to be any
# positive split of t, independently of every other type.
def run(t):
    H = np.array(list(product(range(1,t),repeat=5)),dtype=np.int16)
    total = miss = 0
    exacthist = Counter()
    best = 10**4
    example = None
    # Compute full P for all orders at t<=5; for larger t, compute P
    # only if no full-clique-plus-one certificate exists.
    for A,B in product(first,perms):
        idx = np.arange(len(H))
        orders = A+B
        caps = np.column_stack((H[:,A],t-H[:,B]))
        ends = np.cumsum(caps,axis=1)
        for i in range(5):
            if not len(idx):
                break
            j = (i+1)%5
            ids = [r for r,z in enumerate(orders) if z in (i,j)]
            types = np.array([orders[r] for r in ids])
            subcaps = caps[idx[:,None],ids]
            breaks = np.cumsum(subcaps,axis=1)
            good = np.zeros(len(idx),dtype=bool)
            for r,x in enumerate(orders):
                if x in (i,j) or not any(blue[x,types]):
                    continue
                k = sum(d<r for d in ids)
                s = breaks[:,k-1] if k else np.zeros(len(idx),dtype=np.int16)
                q = 2*t-s
                u = np.where(s<t,q-1,np.where(s==t,t,q))
                v = np.where(s<t,np.minimum(2*t-1,q),np.where(s==t,t,q+1))
                utype = types[(u[:,None]>=breaks[:,:3]).sum(axis=1)]
                vtype = types[(v[:,None]>=breaks[:,:3]).sum(axis=1)]
                good |= blue[x,utype] & blue[x,vtype]
            idx = idx[~good]
        total += len(H)
        miss += len(idx)
        active = np.arange(len(H)) if t<=5 else idx
        if not len(active):
            continue
        w = np.array(orders,dtype=np.int8)[
            (np.arange(5*t)[None,:,None]>=ends[active,None,:-1]).sum(axis=2)]
        if len(idx):
            f = np.searchsorted(active,idx[0])
            assert not clique_plus_one(w[f],t)
        p = score(w)
        exacthist.update(map(int,p))
        z = int(np.argmin(p))
        if p[z]<best:
            best = int(p[z])
            example = (A,B,tuple(map(int,H[active[z]])),''.join(map(str,w[z])))
    print("t",t,"orders",total,"without clique+1",miss,
          "P evaluated on",sum(exacthist.values()),"min P",min(exacthist,default=None),
          "min frequency",exacthist.get(best,0),"min example (A,B,h_by_type,word)",example,
          flush=True)

for t in range(2,8):
    run(t)
```
