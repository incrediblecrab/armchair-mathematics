```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np

# Flip z on a disjoint union of cyclic orbits of partial assignments to y=z*x.
# Unlike a single tournament, assignments can have several positive literals,
# and the union can use many inequivalent orbits and different codimensions.
rng = np.random.default_rng(216037)
start = time.monotonic()
best = []
win = None

def rot(x, j, n):
    return ((x << j) & ((1 << n)-1)) | (x >> (n-j))

def patterns(n, d):
    aa, bb, kk, mm = [], [], [], []
    for k in range(2,d+1):
        supports = math.comb(n,k)
        if supports <= 140000:
            reps = []
            seen = set()
            for inds in it.combinations(range(n),k):
                s = sum(1<<j for j in inds)
                if s not in seen:
                    seen.update(rot(s,j,n) for j in range(n))
                    reps.append(inds)
        else:
            reps = []
            seen = set()
            for _ in range(12000):
                inds = tuple(sorted(rng.choice(n,k,replace=False).tolist()))
                s = sum(1<<j for j in inds)
                key = min(rot(s,j,n) for j in range(n))
                if key not in seen:
                    reps.append(inds)
                    seen.add(key)
        signs = np.array([s for s in range(1,1<<k)
                          if 2*s.bit_count()<=k and
                          2*s.bit_count()*(k-s.bit_count())>=n-1])
        if not len(signs): continue
        for lo in range(0,len(reps),256):
            I = np.array(reps[lo:lo+256])
            coord = 1<<I
            P = (((signs[:,None]>>np.arange(k))&1) @ coord.T).ravel()
            M = (np.broadcast_to(coord.sum(axis=1),(len(signs),len(I))).ravel() ^ P)
            for j in range(1,(n+1)//2):
                ok = ((P&rot(M,j,n))|(M&rot(P,j,n)))!=0
                P,M = P[ok],M[ok]
                if not len(P): break
            if len(P):
                aa.extend(P.tolist()); bb.extend(M.tolist())
                kk.extend([k]*len(P))
                mm.extend(k-2*int(p).bit_count() for p in P)
    return tuple(np.array(x,dtype=np.int64) for x in (aa,bb,kk,mm))

def evaluate(n, A,B,K,M, sel):
    global win
    # Compute the actual support, including cancellations, by integer expansion.
    den = 1 << int(max(K[sel]))
    w = Counter({0:den})
    for i in sel:
        for j in range(n):
            p,m = rot(int(A[i]),j,n),rot(int(B[i]),j,n)
            full = p|m
            t = full
            while True:
                w[t] -= (2*den >> int(K[i])) * (-1)**((t&m).bit_count())
                if not t: break
                t=(t-1)&full
    a,b = abs(w[0]),n*abs(w[1])
    if not b: return 0,None
    d = max(t.bit_count() for t,v in w.items() if v and t.bit_count()%2)
    evens = [t.bit_count() for t,v in w.items() if v and t.bit_count()%2==0]
    e = max(evens,default=0)
    if e:
        H = max(math.sqrt(max(0,d-e)),e*a/b)
    else:
        H = 0 if not a else math.sqrt(d)
    u = round(10**6*H)
    loads = [d*10**12]
    if evens: loads.append(e*10**12+u*u)
    num,load = a*u+b*10**6,max(loads)
    rec = (n,[(int(A[i]),int(B[i])) for i in sel],a,b,den,d,e,u,num,load)
    if num*num>den*den*load: win=rec
    return num/(den*math.sqrt(load)),rec

def run(n,d,budget):
    st=time.monotonic()
    A,B,K,M=patterns(n,d)
    if not len(K): return
    mass=n/2.0**K
    ar=np.array([rot(A,j,n) for j in range(n)])
    br=np.array([rot(B,j,n) for j in range(n)])
    configs=set()
    peak=(0,None)
    rng_order=np.arange(len(K))
    for itn in range(15000):
        if time.monotonic()-st>budget or win: break
        h=rng.choice([-2,-1,-.5,0,.5,1,1.5,2])
        profit=mass*(M-h)
        live=rng_order[profit>0]
        if not len(live): continue
        sel=[]
        while len(live):
            if itn%4==0 and len(live)>1:
                cand=rng.choice(live,min(8,len(live)),replace=False)
                sample=rng.choice(live,min(160,len(live)),replace=False)
                ratios=[]
                for i in cand:
                    ok=np.all(((ar[:,sample]&B[i])|(br[:,sample]&A[i]))!=0,axis=0)
                    ratios.append(profit[i]*(0.12+ok.mean())**0.7)
                i=cand[np.argmax(ratios)]
            else:
                cand=rng.choice(live,min(12,len(live)),replace=False)
                i=cand[np.argmax(profit[cand]*rng.uniform(.35,1.35,len(cand)))]
            sel.append(int(i))
            ok=np.all(((ar[:,live]&B[i])|(br[:,live]&A[i]))!=0,axis=0)
            live=live[ok]
        key=tuple(sorted(sel))
        if key in configs: continue
        configs.add(key)
        # Exact-support recheck the best lower-bound contenders. Treating a
        # cancellation as absent here is search pruning, not an exclusion.
        a=abs(1-2*mass[sel].sum())
        b=2*(mass[sel]*M[sel]).sum()
        if not b: continue
        k=int(max(K[sel]))
        e=k-k%2
        od=k-(k%2==0)
        H=max(math.sqrt(max(0,od-e)),e*a/b)
        score=(a*H+b)/math.sqrt(max(od,e+H*H))
        if score+1e-10>=peak[0] or itn%211==0:
            val,rec=evaluate(n,A,B,K,M,sel)
            if val>peak[0]: peak=val,rec
    print("n,d",n,d,"orbit patterns",len(K),"packings sampled",len(configs),
          "best checked",peak,"seconds",round(time.monotonic()-st,1),flush=True)
    best.append(peak)

for n,d,tm in [(11,5,10),(13,5,10),(13,7,18),(17,7,25),(19,7,25),
               (17,9,35),(19,9,35),(23,9,40),(23,7,20)]:
    if win or time.monotonic()-start>235: break
    run(n,d,tm)
print("Exact win:",win)
```
