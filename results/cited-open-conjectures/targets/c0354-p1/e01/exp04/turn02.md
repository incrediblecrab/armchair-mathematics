```python
from math import comb
from functools import cache
from itertools import product
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

n, p, q, h = 65, 4, 4, 28

@cache
def tail(d, r):
    return sum(comb(d, j) for j in range(r + 1))

B = max(2*tail(p+2*r,r)*tail(q+2*(h-r),h-r) for r in range(h+1))

@cache
def slice_size(e, r):
    return 2*tail(p-e+2*r,r)*tail(q-1+e+2*(h-r),h-r)

def types(r0, r1):
    m = (p+2*r0, p-1+2*r1)
    cuts = np.array(sorted({0,n-1,m[0],m[0]+1,m[1],m[1]+1}))
    d = np.diff(cuts).astype(np.int16)
    x = np.indices(tuple(d+1),dtype=np.int16).reshape(len(d),-1)
    w = np.ones(x.shape[1],dtype=np.int64)
    for a,z in zip(d,x):
        w *= np.array([comb(int(a),i) for i in range(a+1)],dtype=np.int64)[z]
    out = []
    for e,r in enumerate((r0,r1)):
        pre, suf = cuts[1:]<=m[e], cuts[:-1]>m[e]
        ok = ((d[pre,None]-x[pre]).sum(0)<=r) & (x[suf].sum(0)<=h-r)
        ids = np.flatnonzero(ok)
        ids = ids[np.argsort(-w[ids],kind="stable")]
        assert int(w[ids].sum()) == slice_size(e,r)
        out.append((x[:,ids],w[ids]))
    return d,out

def packing(d, sides, k):
    (x,wx),(y,wy) = [(z[:,:k],w[:k]) for z,w in sides]
    a,b = len(wx),len(wy)
    I = np.zeros((a,b),dtype=np.int16)
    O = np.zeros_like(I)
    for size,xx,yy in zip(d,x,y):
        z = xx[:,None]+yy[None,:]-size
        I += np.maximum(z,0)
        O += np.maximum(-z,0)
    i,j = np.nonzero((I<p)|(O<q))
    # Every unit of this integer flow certifies 'scale' sets of cover cost:
    # rounding terminal weights down cannot invalidate that lower bound.
    scale = 1 + (max(int(wx.sum()),int(wy.sum())) >> 22)
    s,t = a+b,a+b+1
    G = coo_matrix((np.r_[wx//scale,wy//scale,np.full(len(i),1<<23)].astype(np.int32),
                    (np.r_[np.full(a,s),np.arange(a,a+b),i],
                     np.r_[np.arange(a),np.full(b,t),a+j])),
                   shape=(t+1,t+1)).tocsr()
    f = maximum_flow(G,s,t,method="dinic")
    return int(f.flow_value)*scale

# Complement, reverse the nonselector coordinates, and swap the slices:
# (r0,r1) and (h-r1,h-r0) have the same optimum when p=q.
counts = Counter()
unresolved = []
strict_gaps = []
for r0,r1 in product(range(h+1),repeat=2):
    if (r0,r1) > (h-r1,h-r0):
        continue
    multiplicity = 1 if r0+r1==h else 2
    W = slice_size(0,r0)+slice_size(1,r1)
    upper = W
    stage = "admission"
    if upper>B:
        d,sides = types(r0,r1)
        for k in (96,256,640,1200):
            upper = min(upper,W-packing(d,sides,k))
            stage = k
            if upper<=B or k>=max(len(w) for _,w in sides):
                break
    if upper<=B:
        counts[stage] += multiplicity
        strict_gaps.append((B-upper,r0,r1))
    else:
        unresolved.append((r0,r1,upper-B))
        counts["unresolved"] += multiplicity

print("product count",B,"ordered split pairs by certificate stage",dict(counts))
print("smallest certified deficits (upper bounds, not asserted optima)",sorted(strict_gaps)[:8])
print("unresolved representatives and upper-bound surpluses",unresolved)
```
