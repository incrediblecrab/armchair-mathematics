```python
from functools import lru_cache, cache
from fractions import Fraction
from math import comb
from time import monotonic
import numpy as np

def C(m,k):
    return comb(m,k) if 0 <= k <= m else 0

@lru_cache(1024)
def lows(m,kmax):
    a = [0]
    for k in range(kmax+1):
        a.append(a[-1]+C(m,k))
    return np.array(a,dtype=object)  # index k+1, including k=-1

@cache
def kat(t,r):
    return sum(comb(t+2*r,k) for k in range(r+1))

@cache
def prof(u):
    L = u+1
    h = L//2
    g = np.zeros((1<<h,L+1),dtype=int)
    for k in range(h-1,-1,-1):
        g[:,k] = g[:,k+1]-((np.arange(1<<h)>>k)&1)
        g[:,L-k] = -g[:,k]
    return g

def expand(v,steps):
    L = v+1
    return tuple(sum(k>=L-i for k in steps)-sum(k>=i for k in steps)
                 for i in range(L+1))

def direct(p,q,r,s,u,v,fs,gs):
    x,y = p+2*r,q+2*s
    f,g = expand(v,fs),expand(u,gs)
    a = p+r
    Y = lows(y-v,s+max(g))
    X = lows(x-u,x-u)
    return sum(C(u,i)*C(v,j)*X[min(x-u+1,max(0,x-u-a+i+f[j+e]+1))]*
               Y[max(0,s-j+g[u-i+1-e]+1)]
               for i in range(u+1) for j in range(min(v,s+max(g))+1)
               for e in (0,1))

def best_split(p,q,r,s,B):
    x,y = p+2*r,q+2*s
    a = p+r
    best = [None,None]  # exactly one nonzero / both nonzero
    cfg = 0
    def save(kind,N,u,v,fs,gi):
        if best[kind] is None or N>best[kind][0]:
            gs = tuple(k for k in range((u+1)//2) if gi>>k&1)
            best[kind] = (int(N),p,q,r,s,u,v,fs,gs)
    for u in range(x+1):
        i = np.arange(u+1)
        g = prof(u)
        ng = len(g)
        capg = (u+1)//2
        cfg += ng*sum(1<<((v+1)//2) for v in range(y+1))
        ci = [C(u,k) for k in range(u+1)]
        def Xcount(i,c):
            return ci[i]*sum(C(x-u,k) for k in range(max(a-i-c,0),x-u+1))
        A0 = np.array([Xcount(k,0) for k in i.tolist()],dtype=object)
        Y0 = lows(y,s+capg)
        G = [g[:,u+1-e-i] for e in (0,1)]
        unpert = sum(Y0[np.maximum(0,s+G[e]+1)] @ A0 for e in (0,1))
        if ng>1:
            gi = 1+int(unpert[1:].argmax())
            save(0,unpert[gi],u,0,(),gi)
        vmax = min(y,2*(s+capg+1))
        if y>vmax:
            # j+e <= s+capg+1 in every feasible set, hence f<=0
            # throughout the reachable ranks for v>vmax. The outermost
            # single step dominates every nonzero f on those ranks.
            # Its only loss is at j=e=0; marking all of Y minimizes it.
            loss = (s+G[0]>=0) @ np.array([ci[k]*C(x-u,a-k) for k in i],
                                          dtype=object)
            vals = unpert-loss
            save(0,vals[0],u,y,(0,),0)
            if ng>1:
                gi = 1+int(vals[1:].argmax())
                save(1,vals[gi],u,y,(0,),gi)
        for v in range(1,vmax+1):
            L = v+1
            h = L//2
            # Clipping |f| to a leaves the X test unchanged beyond the cap.
            cap = min(h,a)
            cols = np.array([[Xcount(k,c) for c in range(-cap,cap+1)]
                             for k in i.tolist()],dtype=object)
            Y = lows(y-v,s+capg)
            J = min(v,s+capg)
            j = np.arange(J+1)
            cj = np.array([C(v,k) for k in range(J+1)],dtype=object)
            W = np.zeros((ng,L+1,2*cap+1),dtype=object)
            for e in (0,1):
                d = Y[np.maximum(0,s-j[None,:,None]+G[e][:,None,:]+1)]
                W[:,e:e+J+1,:] += (d @ cols)*cj[None,:,None]
            dp = W[:,h,cap:cap+1].copy()
            if 2*h!=L:
                dp += W[:,L-h,cap:cap+1]
            history = []
            for k in range(h-1,-1,-1):
                history.append(dp)
                m = min(cap,h-k)
                t = np.arange(m+1)
                new = W[:,k,cap-t] + W[:,L-k,cap+t]
                z = dp.shape[1]
                new[:,0] += dp[:,0]
                if z>1:
                    new[:,1:z] += np.maximum(dp[:,:-1],dp[:,1:])
                if m==z:
                    new[:,-1] += dp[:,-1]
                dp = new
            assert np.array_equal(dp[:,0],unpert)
            for kind,group in ((0,dp[:1,1:]),(1,dp[1:,1:])):
                if not group.size:
                    continue
                idx = np.unravel_index(group.argmax(),group.shape)
                N = int(group[idx])
                if best[kind] is not None and N<=best[kind][0]:
                    continue
                gi,t = int(idx[0])+kind,int(idx[1])+1
                steps = []
                for k,old in enumerate(reversed(history)):
                    if t==old.shape[1] or (t and old[gi,t-1]>old[gi,t]):
                        steps.append(k)
                        t -= 1
                assert t==0
                save(kind,N,u,v,tuple(steps),gi)
    for rec in best:
        assert direct(*rec[1:])==rec[0]
    return best,cfg

# Cross-check the maxima (not just one reconstructed witness) on a small cube.
p,q,r,s = 2,3,1,1
brute = [-1,-1]
for u in range(p+2*r+1):
    for v in range(q+2*s+1):
        for fi in range(1<<((v+1)//2)):
            for gi in range(1<<((u+1)//2)):
                if not (fi or gi):
                    continue
                fs = tuple(k for k in range((v+1)//2) if fi>>k&1)
                gs = tuple(k for k in range((u+1)//2) if gi>>k&1)
                b = int(bool(fi and gi))
                brute[b] = max(brute[b],direct(p,q,r,s,u,v,fs,gs))
assert brute==[rec[0] for rec in best_split(p,q,r,s,0)[0]]

def prod(p,q,d,r):
    return 2*kat(p,r)*kat(q,d-r)

# Bracket the change of optimal split from r0+1 to r0 as q increases.
# Test BOTH splits, not only the optimal one, on both sides of each change.
start = monotonic()
cases = splits = cfgs = 0
closest = gain = None
for p,d,r0 in [(2,18,0),(3,21,0),(2,23,1),(4,16,1),(3,30,1),
                (2,47,0),(5,26,0),(2,35,2),(4,40,1),(2,68,0),(3,54,1)]:
    lo,hi = p,(p+6)*(d+2)
    while lo<hi:
        mid = (lo+hi)//2
        if prod(p,mid,d,r0)>=prod(p,mid,d,r0+1):
            hi = mid
        else:
            lo = mid+1
    for q in (lo-1,lo):
        P = [prod(p,q,d,r) for r in range(d+1)]
        B = max(P)
        assert B==max(P[r0:r0+2])
        cases += 1
        gaps = []
        for r in (r0,r0+1):
            best,cfg = best_split(p,q,r,d-r,B)
            cfgs += cfg
            splits += 1
            one,pair = best
            gaps.append((r,P[r]-B,one[0]-B,pair[0]-B))
            for rec in best:
                if rec[0]>B:
                    print("WIN: (N,p,q,r,s,u,v,f_steps,g_steps), B:",rec,B,flush=True)
                    raise SystemExit
            score = Fraction(pair[0],B)
            entry = (score,pair,B,pair[0]-B,P[r])
            if closest is None or score>closest[0]:
                closest = entry
            if pair[0]>P[r] and (gain is None or score>gain[0]):
                gain = entry
        print("p,q,d,n; (r,base-B,one-B,both-B):",(p,q,d,p+q+2*d+1),gaps,flush=True)
    if monotonic()-start>190:
        break
print("cases, splits, all mark/profile tuples covered:",cases,splits,cfgs)
print("records: N/B, (N,p,q,r,s,u,v,f_steps,g_steps), B, N-B, split product")
print("best relative:",closest)
print("best relative that beats its split:",gain)
```
