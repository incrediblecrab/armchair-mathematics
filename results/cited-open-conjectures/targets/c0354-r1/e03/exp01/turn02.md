```python
from math import comb
from time import monotonic
import numpy as np

def test(s, p, q):
    n = p+q+s
    assert n <= 60  # Every cardinality and every sum of rank bounds fits int64.
    C = np.zeros((n+2, n+2), dtype=np.int64)
    for m in range(n+1):
        for a in range(m+1):
            C[m,a] = comb(m,a)

    def K(m,t):
        r = m-(m-t)%2
        return (1 << (m-r))*sum(comb(r,h) for h in range((r+t)//2,r+1))
    P = max(K(m,p)*K(n-m,q) for m in range(p,n-q+1))

    # Rank p+i. Encode a quota as (x,y): at least p+x ones by cut p+x+y.
    # Peaks (x,y),(c,d) in ranks p+i,p+j certify each other exactly when
    # c-y and x-d are both >= delta=max(0,i+j-s). The natural endpoint
    # paths cannot certify. Thus a peak with x<0 or y>s-i cannot certify
    # any pair (c<=j and d>=0); dropping it only enlarges the layer.
    # We need only 0<=x<=i, 0<=y<=s-i, and two irredundant peaks increase
    # strictly in both coordinates. This reduction does not fix a cut.
    data = []
    cuts = np.arange(s+1)
    for i in range(s+1):
        b = s-i
        sx,sy = np.indices((i+1,b+1)).reshape(2,-1)
        ax,cx = np.triu_indices(i+1,1)
        by,dy = np.triu_indices(b+1,1)
        x = np.concatenate((sx,np.repeat(ax,len(by))))
        y = np.concatenate((sy,np.tile(by,len(ax))))
        c = np.concatenate((sx,np.repeat(cx,len(by))))
        d = np.concatenate((sy,np.tile(dy,len(ax))))
        ok = np.maximum(x-y,c-d) >= max(0,2*i-s)
        x,y,c,d = [t[ok] for t in (x,y,c,d)]
        m1,m2 = x+y,c+d
        w = np.empty(len(x),dtype=np.int64)
        g = np.arange(i+1)
        # Exact prefix-count DP in three blocks, accumulated into upper tails.
        # Prefix counts at the two cuts are p+g and p+h.
        dh = g[None,:]-g[:,None]
        post = C[q+s-cuts[:,None],i-g[None,:]]
        for j1 in np.unique(m1):
            at = np.flatnonzero(m1 == j1)
            pre = C[p+j1,np.where(j1>=g,j1-g,n+1)]
            mid = C[np.where(cuts>=j1,cuts-j1,n+1)[:,None,None],
                    np.where(dh>=0,dh,n+1)[None,:,:]]
            joint = pre[None,:,None]*mid*post[:,None,:]
            tails = joint[:,::-1,::-1].cumsum(axis=1).cumsum(axis=2)[:,::-1,::-1]
            w[at] = tails[m2[at],x[at],c[at]]
        assert (w>0).all() and int(w.max()) <= comb(n,p+i)
        # The last value means the whole rank is absent.
        data.append(tuple(np.append(t,0) for t in (x,y,c,d,w)))

    def summarize(j):
        x,y,c,d,w = data[j]
        b = s-j
        grid = np.full((j+2,b+2),0 if active[j][-1] else -1,dtype=np.int64)
        ids = np.flatnonzero(active[j][:-1])
        np.maximum.at(grid,(x[ids],y[ids]+1),w[ids])
        np.maximum.at(grid,(c[ids],d[ids]+1),w[ids])
        grid = np.maximum.accumulate(grid[::-1],axis=0)[::-1]
        return np.maximum.accumulate(grid,axis=1),int(w[active[j]].max())

    active = [np.ones(len(row[-1]),dtype=bool) for row in data]
    summaries = [summarize(i) for i in range(s+1)]
    order = sorted(range(s+1),key=lambda i:-summaries[i][1])
    changes = []
    for sweep in range(1,21):
        any_change = False
        for i in order:
            x,y,c,d,w = data[i]
            ids = np.flatnonzero(active[i])
            X,Y,U,V = (a[ids] for a in (x,y,c,d))
            ub = w[ids].copy()
            valid = np.ones(len(ids),dtype=bool)
            for j,(grid,mx) in enumerate(summaries):
                if j == i:
                    continue
                delta = max(0,i+j-s)
                def query(A,B):
                    return grid[np.minimum(B+delta,j+1),
                                np.clip(A-delta+1,0,s-j+1)]
                term = np.maximum(query(X,Y),query(U,V))
                if ids[-1] == len(w)-1:
                    term[-1] = mx
                valid &= term>=0
                ub += term
            keep = valid & (ub>P)
            if keep.all():
                continue
            active[i][ids[~keep]] = False
            highest = int(ub[valid].max()) if valid.any() else None
            changes.append((p+i,len(ids),int(keep.sum()),highest))
            if not keep.any():
                print("EXACT", (n,p,q), "slack",s, "quota max = product",P,
                      "closing rank / max viable star bound", (p+i,highest),
                      "sweeps",sweep, flush=True)
                if (n,p,q)==(17,2,2):
                    print("17 certificate (rank,prior values,surviving values,max upper bound)",
                          changes, flush=True)
                return True
            summaries[i] = summarize(i)
            any_change = True
        if not any_change:
            break
    print("UNRESOLVED", (n,p,q), "P",P,"surviving domain sizes",
          [int(z.sum()) for z in active],flush=True)
    return False

start = monotonic()
done = 0
for s in (13,15,17,19,21,23,25,27,29,31,33,35,37,39,41):
    pairs = [(2,2),(2,3),(3,5),(2,8),(6,6),(4,12)]
    if s in (13,19,25,31):
        pairs += [(2,16),(8,13),(12,12)]
    for p,q in pairs:
        if p+q+s <= 60:
            done += test(s,p,q)
        if monotonic()-start > 235:
            break
    if monotonic()-start > 235:
        break
print("closed instances",done,"elapsed",round(monotonic()-start,2))
```
