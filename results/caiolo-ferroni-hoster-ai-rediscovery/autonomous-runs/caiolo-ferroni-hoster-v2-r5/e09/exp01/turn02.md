```python
from itertools import combinations, product
from math import comb
from functools import lru_cache
import numpy as np

# Extend the same test to arbitrary positive integer row parameters.
# Along an occupancy flag, all binomials involving the size of one block
# occur at its unique transition from partial to full. Their degree is at
# most k-1 per block, hence at most D=3(k-1) per row in B^{-1}Z.
# Consequently the (D+1)^3 Newton interpolation grid is exact.
def run(k, pappus):
    D = 3*(k-1)
    grid = list(product(range(D+1), repeat=3))
    n = np.asarray([[k+1+p[s] for p in grid] for s in range(3)], dtype=object)
    width = len(grid)
    X = np.indices((k+1,)*9, dtype=np.int16).reshape(9,-1).T.copy()
    total = X.sum(axis=1, dtype=np.int16)
    lines = [frozenset(int(c)-1 for c in s)
             for s in ["123","456","157","247","168","348","269","359"]
             + (["789"] if pappus else [])]
    lines = lines + [p for p in combinations(range(9),2)
                     if not any(set(p) <= l for l in lines)]
    R = np.minimum(total,3*k)
    for i in range(9):
        R = np.minimum(R,k+total-X[:,i])
    for l in lines:
        R = np.minimum(R,2*k+total-X[:,list(l)].sum(axis=1,dtype=np.int16))
    flat = np.ones(len(X),dtype=bool)
    for i in range(9):
        q = np.flatnonzero(X[:,i]<k)
        flat[q] &= R[q+(k+1)**(8-i)] > R[q]
    V = X[flat]
    mask = (V==k) @ (1 << np.arange(9))
    loose = (V*(V<k)).sum(axis=1)
    keys, first, grp = np.unique(32*mask+loose,return_index=True,return_inverse=True)
    grp = grp.ravel()
    rank = R[flat][first].astype(int).tolist()
    assert np.array_equal(np.array(rank)[grp],R[flat])
    order = sorted(range(len(first)),key=rank.__getitem__)
    top = order[-1]
    assert keys[top] == 32*511 and rank[top] == 3*k

    @lru_cache(None)
    def weight(code):
        w = np.ones(width,dtype=object)
        for s in range(3):
            h1, h2 = (code >> (4*s))&3, (code >> (4*s+2))&3
            if h1:
                w *= n[s]**h1
            if h2:
                w *= ((n[s]*(n[s]-1))//2)**h2
        return w

    F = {}
    for j in order:
        r = rank[j]
        if r == 0:
            F[j] = np.ones((1,width),dtype=object)
            continue
        v = V[first[j]]
        take = np.all(V<=v,axis=1)
        U = V[take]
        code = np.zeros(len(U),dtype=np.int64)
        mult = np.ones(len(U),dtype=np.int64)
        for i in range(9):
            if v[i] == k:
                for h in range(1,k):
                    code += (U[:,i]==h) * (1 << (4*(i//3)+2*(h-1)))
            else:
                mult *= np.array([comb(int(v[i]),h) for h in range(int(v[i])+1)])[U[:,i]]
        bins, rev = np.unique(grp[take]*4096+code,return_inverse=True)
        agg = np.zeros(len(bins),dtype=np.int64)
        np.add.at(agg,rev.ravel(),mult)
        assert int(mult.max()) <= 2**9 and len(U) <= 4**9
        counts = {}
        for b,c in zip(bins,agg):
            i, e = divmod(int(b),4096)
            if i not in counts:
                counts[i] = np.zeros(width,dtype=object)
            counts[i] += int(c)*weight(e)
        assert np.all(counts.pop(j)==1)
        f = np.zeros((r+1,width),dtype=object)
        if j==top:
            z = f.copy()
        for i,c in counts.items():
            d = r-rank[i]
            assert d>0
            term = ((-1)**(d+1))*c*F[i]
            for a in range(d+1):
                f[a:a+rank[i]+1] += term
            if j==top:
                z[d:] -= term
        F[j] = f
    H = f+z
    assert not np.any(H[-1]) and np.array_equal(H[:-1],H[-2::-1])
    rem = H[:-1].copy()
    g = []
    for h in range((r-1)//2+1):
        a = rem[h].copy()
        g.append(a)
        for e in range(r-2*h):
            rem[h+e] -= comb(r-1-2*h,e)*a
    assert not np.any(rem)

    def newton(v):
        a = v.reshape((D+1,)*3).copy()
        for axis in range(3):
            b = a.swapaxes(0,axis)
            for h in range(1,D+1):
                b[h:] = b[h:]-b[h-1:-1]
        return a

    gn = [newton(v) for v in g]
    def evaluate(abc):
        return tuple(sum(int(c)*comb(abc[0]-1,i)*comb(abc[1]-1,j)*comb(abc[2]-1,l)
                         for (i,j,l),c in np.ndenumerate(a)) for a in gn)

    print("k, line 789:",k,pappus,"interpolated checkpoint (1,8,64):",evaluate((1,8,64)),flush=True)
    cuts = [(-1,4,-1)] if k==2 else [(-1,1,-1),(-1,4,1),(-1,32,-1)]
    margins = [("leading",gn[-1]),("constant",gn[0])]
    m = len(g)-1
    for p,q,sgn in cuts:
        margins.append((str((p,q,sgn)),sgn*sum(p**h*q**(m-h)*a for h,a in enumerate(gn))))
    for label,a in margins:
        neg = [tuple(map(int,idx)) for idx,v in np.ndenumerate(a) if v<0]
        print(label,"origin",int(a[0,0,0]),"npositive",int(np.sum(a>0)),
              "min positive",min(int(x) for x in a.flat if x>0),
              "nnegative",len(neg),"first negative",neg[:3],flush=True)

for k in (2,3):
    for p in (False,True):
        run(k,p)
```
