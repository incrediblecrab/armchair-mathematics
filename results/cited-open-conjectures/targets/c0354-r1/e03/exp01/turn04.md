```python
from math import comb, gcd
from time import monotonic
from functools import lru_cache
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def plane(s, deadline):
    # Test the entire p,q>=2 plane at one slack, in the same two-quota class.
    # Reverse-complement interchanges p,q and preserves the class, so q>=p suffices.
    d = s//2
    uv = [(u,h-u) for h in range(d+1) for u in range(h+1)]
    H = len(uv)
    diff = np.array([[(-1)**(a+b-u-v)*C(a,u)*C(b,v) if u<=a and v<=b else 0
                      for a,b in uv] for u,v in uv], dtype=np.int64)
    G, coeff = [], []
    for i in range(s+1):
        b = s-i
        sx,sy = np.indices((i+1,b+1)).reshape(2,-1)
        ax,cx = np.triu_indices(i+1,1)
        by,dy = np.triu_indices(b+1,1)
        X,Y,U,V = (np.r_[sx,np.repeat(ax,len(by))], np.r_[sy,np.tile(by,len(ax))],
                   np.r_[sx,np.repeat(cx,len(by))], np.r_[sy,np.tile(dy,len(ax))])
        good = np.maximum(X-Y,U-V)>=max(0,2*i-s)
        X,Y,U,V = (a[good] for a in (X,Y,U,V))
        G.append(tuple(np.r_[a,0] for a in (X,Y,U,V)))
        m1,m2 = X+Y,U+V
        samples = np.zeros((len(X)+1,H),dtype=np.int64)
        for j in np.unique(m1):
            ids = np.flatnonzero(m1==j)
            mid = np.array([[[C(l-int(j),h-g) for h in range(i+1)] for g in range(i+1)]
                            for l in range(s+1)],dtype=np.int64)
            for column,(p,q) in enumerate(uv):
                pre = np.array([C(p+int(j),int(j)-g) for g in range(i+1)])
                post = np.array([[C(q+s-l,i-h) for h in range(i+1)] for l in range(s+1)])
                joint = mid*pre[None,:,None]*post[:,None,:]
                tail = joint[:,::-1,::-1].cumsum(1).cumsum(2)[:,::-1,::-1]
                samples[ids,column] = tail[m2[ids],X[ids],U[ids]]
        # Each entry is a coefficient of binom(p,u)binom(q,v). For a
        # self-witness peak one has u+v<=min(i,s-i), hence total degree <=d.
        coeff.append(samples @ diff)
    def block(t,a):
        return sum(C(t+2*a,j) for j in range(a+1))
    products = np.array([[(1<<(s%2))*block(p,a)*block(q,d-a) for p,q in uv]
                         for a in range(d+1)],dtype=np.int64)
    coeff.append(products @ diff)
    master = np.vstack(coeff)
    assert master.min()>=0
    bounds = np.cumsum([0]+[len(z) for z in coeff])
    master_max = int(master.max())
    calls = [0,0,0]
    max_line_shift = 0

    def add(o,A,x,B=(0,0),y=0):
        return (o[0]+x*A[0]+y*B[0],o[1]+x*A[1]+y*B[1])

    @lru_cache(maxsize=4096)
    def close(o,A,B):
        if monotonic()>deadline:
            raise TimeoutError
        calls[int(A!=(0,0))+int(B!=(0,0))] += 1
        # Transform into the nonnegative basis binom(x,h)binom(y,k) on
        # (p,q)=o+x*A+y*B.  Zero directions give lines and single points.
        hk = [z for z in uv if (A!=(0,0) or not z[0]) and (B!=(0,0) or not z[1])]
        evals = [add(o,A,x,B,y) for x,y in hk]
        M = np.array([[C(p,u)*C(q,v) for p,q in evals] for u,v in uv],dtype=object)
        ids = [uv.index(z) for z in hk]
        M = M @ diff[np.ix_(ids,ids)].astype(object)
        assert M.min()>=0
        safe = H*master_max*int(M.max())*(s+2) < (1<<62)
        W = master @ (M.astype(np.int64) if safe else M)
        w = [W[bounds[i]:bounds[i+1]] for i in range(s+2)]
        P = w.pop()
        active = [np.ones(len(z),dtype=bool) for z in w]
        def summarize(i):
            x,y,c,e = G[i]
            z = np.flatnonzero(active[i][:-1])
            grid = np.full((i+2,s-i+2,len(hk)),0 if active[i][-1] else -1,dtype=W.dtype)
            for a,b in ((x,y),(c,e)):
                np.maximum.at(grid,(a[z],b[z]+1),w[i][z])
            grid = np.maximum.accumulate(grid[::-1],axis=0)[::-1]
            return np.maximum.accumulate(grid,axis=1), w[i][active[i]].max(axis=0)
        S = [summarize(i) for i in range(s+1)]
        order = sorted(range(s+1),key=lambda i:-int(S[i][1][0]))
        while True:
            changed = False
            for i in order:
                idx = np.flatnonzero(active[i])
                x,y,c,e = (a[idx] for a in G[i])
                ub = w[i][idx].copy()
                valid = np.ones(len(idx),dtype=bool)
                for j,(grid,mx) in enumerate(S):
                    if i==j:
                        continue
                    delta = max(0,i+j-s)
                    def query(a,b):
                        return grid[np.minimum(b+delta,j+1),np.clip(a-delta+1,0,s-j+1)]
                    term = np.maximum(query(x,y),query(c,e))
                    if idx[-1]==len(w[i])-1:
                        term[-1] = mx
                    valid &= term[:,0]>=0
                    ub += term
                keep = valid
                for product in P:
                    keep &= np.any(ub>product,axis=1)
                if keep.all():
                    continue
                if not keep.any():
                    return True
                active[i][idx[~keep]] = False
                S[i] = summarize(i)
                changed = True
            if not changed:
                return False

    origin = (2,2)
    zero = (0,0)
    def line(o,A):
        nonlocal max_line_shift
        for L in (0,1,3,8,16,32,64,128,256):
            if close(add(o,A,L),A,zero):
                max_line_shift = max(max_line_shift,L)
                return all(close(add(o,A,j),zero,zero) for j in range(L))
        return False

    def sector(A,B,depth=0):
        assert A[0]*B[1]-A[1]*B[0]==1
        for T in (0,1,3,8,16,32,64,128):
            if close(add(origin,A,T,B,T),A,B):
                # The remaining strips are lines. x<T: allow all y.
                # y<T: only x>=T remains.
                for j in range(T):
                    if not line(add(origin,A,j),B) or not line(add(origin,A,T,B,j),A):
                        print("OPEN EDGE",s,A,B,T,j,flush=True)
                        return False
                print("CLOSED CONE",s,A,B,"bulk offset",T,flush=True)
                return True
        if depth<2:
            mid = add(A,B,1)
            return sector(A,mid,depth+1) and sector(mid,B,depth+1)
        print("OPEN CONE",s,A,B,flush=True)
        return False

    # Start at the ratios where adjacent product splits tie in leading
    # degree. Intermediate Farey rays make every sector unimodular.
    fan = [(1,1),(0,1)]
    for a in range(d+1):
        u,v = a+1,d-a
        if v<=u:
            continue
        g = gcd(u,v)
        target = (u//g,v//g)
        while target not in fan:
            for j,(A,B) in enumerate(zip(fan,fan[1:])):
                if A[0]*v>A[1]*u and B[0]*v<B[1]*u:
                    fan.insert(j+1,add(A,B,1))
                    break
            else:
                raise AssertionError(target)
    ok = [sector(A,B) for A,B in zip(fan,fan[1:])]
    print("PLANE",s,"ALL p,q>=2" if all(ok) else "PARTIAL",
          "initial sectors",sum(ok),"/",len(ok),"comparisons point/line/cone",calls,
          "largest line shift",max_line_shift,flush=True)
    return all(ok)

start = monotonic()
try:
    for s in (13,12,15,14,17,16,19,18):
        if not plane(s,start+260):
            break
except TimeoutError:
    print("budget reached; only explicitly closed domains count",flush=True)
```
