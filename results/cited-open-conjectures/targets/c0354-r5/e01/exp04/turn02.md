```python
from functools import cache
from fractions import Fraction
from math import comb
from time import monotonic
import numpy as np

@cache
def tail(m):
    row = [0]*(m+2)
    for k in range(m,-1,-1):
        row[k] = row[k+1] + comb(m,k)
    return np.array(row,dtype=np.int64)

@cache
def profiles(v):
    L = v+1
    h = L//2
    a = np.zeros((1<<h,L+1),dtype=np.int64)
    masks = np.arange(1<<h)
    for k in range(h-1,-1,-1):
        a[:,k] = a[:,k+1] - ((masks>>k)&1)
        a[:,L-k] = -a[:,k]
    return a

def kat(p,r):
    return int(tail(p+2*r)[p+r])

def optimize(p,q,r,s,u,v):
    # Enumerate the shorter profile; complementing F exchanges the two sides.
    if v>u:
        one,both,f,g = optimize(q,p,s,r,v,u)
        return one,both,g,f
    x,y = p+2*r,q+2*s
    assert x+y+1 <= 62
    i,j = np.arange(u+1),np.arange(v+1)
    ci = np.array([comb(u,int(k)) for k in i])
    cj = np.array([comb(v,int(k)) for k in j])
    f = profiles(v)
    A = []
    for e in (0,1):
        hX = p+r-i[None,:,None]-f[:,None,j+e]
        A.append(tail(x-u)[np.clip(hX,0,x-u+1)]*ci[None,:,None]*cj)
    L = u+1
    h = L//2
    def contribution(k,m):
        ts = np.arange(m+1)
        z = np.zeros((len(f),m+1),dtype=np.int64)
        for rank,sign in ((k,-1),(L-k,1)):
            if rank==k and sign==1 and k==L-k:
                continue
            lookup = tail(y-v)[np.clip(q+s-v+j[:,None]-sign*ts,0,y-v+1)]
            for e in (0,1):
                ii = u+1-e-rank
                if 0<=ii<=u:
                    z += A[e][:,ii,:] @ lookup
        return z
    # At mirrored ranks k and L-k, the credits are -t,+t.
    # Moving one rank outwards either keeps t unchanged or increases it by 1.
    dp = contribution(h,0)
    history = {}
    for k in range(h-1,-1,-1):
        history[k] = dp
        m = h-k
        new = contribution(k,m)
        new[:,0] += dp[:,0]
        new[:,-1] += dp[:,-1]
        if m>1:
            new[:,1:-1] += np.maximum(dp[:,:-1],dp[:,1:])
        dp = new
    base = 2*kat(p,r)*kat(q,s)
    assert int(dp[0,0])==base
    one = max(int(dp[1:,0].max(initial=-1)),int(dp[0,1:].max(initial=-1)))
    if h==0 or len(f)==1:
        return one,-1,(),()
    fi,t = np.unravel_index(dp[1:,1:].argmax(),dp[1:,1:].shape)
    fi,t = int(fi)+1,int(t)+1
    both = int(dp[fi,t])
    g = [0]*(L+1)
    for k in range(h):
        g[k],g[L-k] = -t,t
        prev = history[k][fi]
        if t==len(prev) or (t and prev[t-1]>prev[t]):
            t -= 1
    return one,both,tuple(map(int,f[fi])),tuple(g)

def direct(p,q,r,s,u,v,f,g):
    x,y = p+2*r,q+2*s
    def T(m,h):
        return int(tail(m)[min(m+1,max(0,h))])
    return sum(comb(u,i)*comb(v,j)*T(x-u,p+r-i-f[j+e])*
               T(y-v,q+s-v+j-g[u-i+1-e])
               for i in range(u+1) for j in range(v+1) for e in (0,1))

for args in ((2,3,2,2,4,3),(3,2,3,1,2,4),(2,2,2,1,1,1)):
    p,q,r,s,u,v = args
    one,both,f,g = optimize(*args)
    assert both==direct(*args,f,g)==max(
        direct(*args,ff,gg) for ff in profiles(v)[1:] for gg in profiles(u)[1:])
    assert one==max(direct(*args,ff,gg) for a,ff in enumerate(profiles(v))
                    for b,gg in enumerate(profiles(u)) if (a==0)!=(b==0))

cases = [(2,2,12),(2,5,12),(3,7,10),(6,9,10),(2,2,18),(2,12,14),
         (4,4,14),(3,4,15),(9,12,9),(2,8,16),(5,9,13),(3,3,18)]
start = monotonic()
closest = lifted = None
total_all = total_paired = total_marks = total_splits = 0
for p,q,d in cases:
    n = p+q+2*d+1
    products = [2*kat(p,r)*kat(q,d-r) for r in range(d+1)]
    B = max(products)
    best = None
    single = -1
    cfg = pcfg = marks = 0
    for r in sorted(range(d+1),key=lambda a:-products[a]):
        s = d-r
        for u in range(p+2*r+1):
            for v in range(q+2*s+1):
                nf,ng = 1<<((v+1)//2),1<<((u+1)//2)
                cfg += nf*ng
                pcfg += (nf-1)*(ng-1)
                marks += 1
                one,N,f,g = optimize(p,q,r,s,u,v)
                single = max(single,one)
                if N<0:
                    continue
                args = (p,q,r,s,u,v)
                rec = (Fraction(N,B),args,f,g,N,B,N-B,products[r])
                if best is None or rec[0]>best[0]:
                    best = rec
                if N>products[r] and (lifted is None or rec[0]>lifted[0]):
                    lifted = rec
                if max(one,N)>B:
                    if one>B:
                        # With one credit zero its corresponding marks are immaterial.
                        for ff in profiles(v):
                            if direct(*args,ff,[0]*(u+2))>B:
                                print("ONE-SIDED WIN",args,ff.tolist(),[0]*(u+2),B,flush=True)
                                raise SystemExit
                        for gg in profiles(u):
                            if direct(*args,[0]*(v+2),gg)>B:
                                print("ONE-SIDED WIN",args,[0]*(v+2),gg.tolist(),B,flush=True)
                                raise SystemExit
                    assert direct(*args,f,g)==N
                    print("PAIRED WIN",rec,flush=True)
                    raise SystemExit
    assert direct(*best[1],best[2],best[3])==best[4]
    total_all += cfg
    total_paired += pcfg
    total_marks += marks
    total_splits += d+1
    if closest is None or best[0]>closest[0]:
        closest = best
    print("p,q,d; all splits/marks/profiles; best one-B, both-B, B; best r,s,u,v:",
          (p,q,d),cfg,single-B,best[6],B,best[1][2:],flush=True)
    if monotonic()-start>225:
        break
print("splits, marked splits, profiles covered, both-nonzero profiles covered:",
      total_splits,total_marks,total_all,total_paired)
print("records: N/B, (p,q,r,s,u,v), f, g, N, B, N-B, unperturbed split size")
print("best paired relative to global product:",closest)
print("closest paired that strictly improves its own split:",lifted)
```
