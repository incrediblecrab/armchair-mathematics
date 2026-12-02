```python
from math import comb
from time import monotonic
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def ray(s, symmetric, deadline):
    # p=q=t or p=2,q=t. Prove equality for the entire integer ray t>=2.
    # After removing peaks incapable of certifying any pair, peak (x,y)
    # means >=p+x ones by position p+x+y at rank p+i.
    d = s//2
    cuts = np.arange(s+1)
    geometry, samples = [], []
    for i in range(s+1):
        b = s-i
        sx,sy = np.indices((i+1,b+1)).reshape(2,-1)
        ax,cx = np.triu_indices(i+1,1)
        by,dy = np.triu_indices(b+1,1)
        X = np.r_[sx,np.repeat(ax,len(by))]
        Y = np.r_[sy,np.tile(by,len(ax))]
        U = np.r_[sx,np.repeat(cx,len(by))]
        V = np.r_[sy,np.tile(dy,len(ax))]
        good = np.maximum(X-Y,U-V)>=max(0,2*i-s)
        X,Y,U,V = (a[good] for a in (X,Y,U,V))
        geometry.append((X,Y,U,V))
        m1,m2 = X+Y,U+V
        g = np.arange(i+1)
        groups = []
        for j1 in np.unique(m1):
            ids = np.flatnonzero(m1==j1)
            mid = np.array([[[C(j2-int(j1),h-g0) for h in range(i+1)]
                              for g0 in range(i+1)] for j2 in range(s+1)],
                           dtype=np.int64)
            groups.append((int(j1),ids,mid))
        vals = []
        # Degree <=d: if the first p positions miss u and the last q
        # contain v, any self-certifying peak gives u<=y and v<=i-x,
        # whence u+v<=i-max(0,2*i-s)<=d. For each middle trace the
        # multiplicity is binom(p,u)*binom(q,v). Interpolate exactly.
        for t in range(2,2+d+2):
            p,q = (t if symmetric else 2),t
            assert p+q+s <= 60
            w = np.zeros(len(X)+1,dtype=np.int64)
            post = np.array([[C(q+s-j,i-h) for h in range(i+1)]
                             for j in range(s+1)],dtype=np.int64)
            for j1,ids,mid in groups:
                pre = np.array([C(p+j1,j1-h) for h in range(i+1)])
                joint = mid*pre[None,:,None]*post[:,None,:]
                tail = joint[:,::-1,::-1].cumsum(1).cumsum(2)[:,::-1,::-1]
                w[ids] = tail[m2[ids],X[ids],U[ids]]
            vals.append(w)
        samples.append(np.array(vals).T)

    def products(t):
        p,q = (t if symmetric else 2),t
        def block(h,a):
            return sum(C(h+2*a,j) for j in range(a+1))
        return [(1 << (s%2))*block(p,a)*block(q,d-a) for a in range(d+1)]

    def newton(w):
        coeff = []
        for j in range(d+1):
            coeff.append(w[:,0])
            w = np.diff(w,axis=1)
        assert not w.any()
        A = np.stack(coeff,axis=1).astype(object)
        assert A.min()>=0
        return A

    polys = [newton(w) for w in samples]
    prod = newton(np.array([products(t) for t in range(2,2+d+2)],
                            dtype=np.int64).T)

    def close(T, infinite):
        # Vandermonde translates the nonnegative Newton basis to t=T+z.
        translate = np.array([[C(T-2,a-h) for h in range(d+1 if infinite else 1)]
                              for a in range(d+1)],dtype=object)
        W = [v @ translate for v in polys]
        P = prod @ translate
        dtype = object
        if sum(int(w.max()) for w in W) < (1<<62) and P.max() < (1<<62):
            dtype = np.int64
            W = [w.astype(dtype) for w in W]
            P = P.astype(dtype)
        H = P.shape[1]
        active = [np.ones(len(w),dtype=bool) for w in W]

        def summary(i):
            X,Y,U,V = geometry[i]
            w = W[i]
            ids = np.flatnonzero(active[i][:-1])
            grid = np.full((i+2,s-i+2,H),0 if active[i][-1] else -1,dtype=dtype)
            for x,y in ((X,Y),(U,V)):
                np.maximum.at(grid,(x[ids],y[ids]+1),w[ids])
            grid = np.maximum.accumulate(grid[::-1],axis=0)[::-1]
            return np.maximum.accumulate(grid,axis=1), w[active[i]].max(axis=0)

        sums = [summary(i) for i in range(s+1)]
        order = sorted(range(s+1),key=lambda i:-int(sums[i][1][0]))
        while True:
            changed = False
            for i in order:
                if monotonic()>deadline:
                    raise TimeoutError
                ids = np.flatnonzero(active[i])
                X,Y,U,V = (np.r_[a,0][ids] for a in geometry[i])
                ub = W[i][ids].copy()
                valid = np.ones(len(ids),dtype=bool)
                for j,(grid,mx) in enumerate(sums):
                    if i==j:
                        continue
                    delta = max(0,i+j-s)
                    def query(A,B):
                        return grid[np.minimum(B+delta,j+1),
                                    np.clip(A-delta+1,0,s-j+1)]
                    v = np.maximum(query(X,Y),query(U,V))
                    if ids[-1]==len(W[i])-1:
                        v[-1] = mx
                    valid &= v[:,0]>=0
                    ub += v
                # A different product split is allowed for each center.
                # All coefficient comparisons are integers; binom(z,h)>=0.
                keep = valid.copy()
                for b in P:
                    keep &= np.any(ub>b,axis=1)
                if keep.all():
                    continue
                changed = True
                active[i][ids[~keep]] = False
                if not keep.any():
                    return True, i
                sums[i] = summary(i)
            if not changed:
                return False, [int(mask.sum()) for mask in active]

    tag = "p=q=t" if symmetric else "p=2,q=t"
    for T in (2,4,8,16,32,64,128,256):
        ok,details = close(T,True)
        if ok:
            break
    if not ok:
        print("TAIL NOT CLOSED",s,tag,T,details,flush=True)
        return
    print("TAIL EXACT",s,tag,"all t >=",T,"closing rank p+",details,flush=True)
    gaps = []
    for t in range(2,T):
        ok,_ = close(t,False)
        if not ok:
            gaps.append(t)
    print("RAY",s,tag,"exact quota maximum = max over splits for every integer t>=2",
          "except unresolved",gaps,flush=True)

deadline = monotonic()+260
try:
    for s in (13,12,15,14,17,16,19,18,21,20,23,22):
        for symmetric in (True,False):
            ray(s,symmetric,deadline)
except TimeoutError:
    print("time budget reached; only completed comparisons above count")
```
