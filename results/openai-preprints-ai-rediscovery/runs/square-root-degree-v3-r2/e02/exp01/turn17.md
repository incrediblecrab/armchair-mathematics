```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as F

import numpy as np
from scipy.optimize import minimize

# Change the Fourier basis by replacing one input with a parity of inputs.
# This preserves Booleanity and balance but need not preserve degree.
# If the replacement mask is s and contains j, every old support mask t
# containing j becomes t XOR (s XOR {j}); other support masks do not change.
rng = np.random.default_rng(63017)

def tree(t):
    if t == 0:
        return 1, {1: F(1)}
    l,p = tree(t[0])
    r,q = tree(t[1])
    z = 1 << (l+r)
    w = {}
    for h,v in p.items():
        w[h] = w[h|z] = v/2
    for h,v in q.items():
        w[h<<l] = v/2
        w[(h<<l)|z] = -v/2
    return l+r+1,w

def cyclic(ks):
    n=sum(ks)
    offs=np.cumsum([0]+ks[:-1]).tolist()
    a=[((1<<k)-1)<<o for k,o in zip(ks,offs)]
    w=Counter({0:F(1)})
    for i,k in enumerate(ks):
        j=(i+1)%3
        t=a[i]
        while True:
            p=F((-1)**t.bit_count(),1<<k)
            s=a[j]
            while True:
                q=int(s==0)-F(1+(-1)**s.bit_count(),1<<ks[j])
                w[t|s]-=2*p*q
                if not s: break
                s=(s-1)&a[j]
            if not t: break
            t=(t-1)&a[i]
    return n+1,{t if t.bit_count()%2 else t|(1<<n):v for t,v in w.items() if v}

def search(name, inst, budget):
    start=time.monotonic()
    n,pol=inst
    assert 0 not in pol and sum(v*v for v in pol.values())==1
    den=math.lcm(*(v.denominator for v in pol.values()))
    orig=np.array(list(pol),dtype=np.int64)
    coeff=np.array([int(abs(v)*den) for v in pol.values()],dtype=np.int64)
    eye=1<<np.arange(n)
    at={int(s):int(c) for s,c in zip(orig,coeff)}
    seen=set()
    best=(-1,None)
    win=None
    def score(ts,bs):
        # A feasible primal lower bound, simultaneously for a batch of bases.
        M=((ts[:,:,None]&eye)!=0).astype(float)
        B=bs/den
        batch=np.arange(len(ts))
        c=np.maximum(M.mean(axis=1),1e-8)
        out=np.zeros(len(ts))
        for j in range(24):
            u=B/c
            loads=(M@(u*u)[:,:,None])[:,:,0]
            idx=loads.argmax(axis=1)
            out=np.maximum(out,(B*u).sum(axis=1)/np.sqrt(np.maximum(1e-20,loads[batch,idx])))
            rate=2/(5+j)
            c=np.maximum((1-rate)*c+rate*M[batch,idx],1e-8)
        return out
    def polish(ts,b,base):
        nonlocal best,win
        M=((ts[:,None]&eye)!=0).astype(float)
        B=b/den
        sol=minimize(lambda x:-B@x,np.full(n,1/math.sqrt(n)),jac=lambda x:-B,
            bounds=[(0,1)]*n,constraints=[dict(type='ineq',fun=lambda x:1-M@(x*x),
                jac=lambda x:-2*M*x)],method='SLSQP',options={'ftol':1e-12,'maxiter':120})
        u=np.maximum(0,np.rint(10**6*sol.x)).astype(np.int64)
        load=int(max(M.astype(np.int64)@(u*u)))
        if not load: return
        num=int(b@u)
        val=num/(den*math.sqrt(load))
        rec=(base.tolist(),b.tolist(),u.tolist(),num,den,load)
        if val>best[0]: best=val,rec
        if num*num>den*den*load: win=rec
    b0=np.array([at.get(int(s),0) for s in eye])
    pool=[(orig.copy(),b0.copy(),eye.copy())]
    polish(*pool[0])
    epochs=0
    while time.monotonic()-start<budget and not win:
        nextpool=[]
        for t,b,base in pool:
            j,s=np.nonzero((t[None,:]&eye[:,None])!=0)
            ok=t[s]!=eye[j]
            j,s=j[ok],s[ok]
            if len(j)>220:
                # Favor large replacement coefficients but occasionally take small ones.
                p=.18+coeff[s]/coeff.max()
                take=rng.choice(len(j),220,replace=False,p=p/p.sum())
                j,s=j[take],s[take]
            if not len(j): continue
            bases=np.tile(base,(len(j),1))
            bases[np.arange(len(j)),j]=orig[s]
            good=[]
            for h,key in enumerate(np.sort(bases,axis=1).tolist()):
                key=tuple(key)
                if key not in seen:
                    seen.add(key);good.append(h)
            if not good: continue
            j,s,bases=j[good],s[good],bases[good]
            bs=np.tile(b,(len(j),1))
            bs[np.arange(len(j)),j]=coeff[s]
            ts=t[None,:]^(((t[None,:]&eye[j,None])!=0)*(t[s]^eye[j])[:,None])
            val=np.concatenate([score(ts[k:k+48],bs[k:k+48]) for k in range(0,len(ts),48)])
            for h in np.argsort(val)[-2:]:
                if val[h]>best[0]-.003:
                    polish(ts[h],bs[h],bases[h])
                    if win: break
            rank=val+rng.uniform(0,.075,len(ts))
            for h in np.argsort(rank)[-6:]:
                nextpool.append((rank[h],ts[h],bs[h],bases[h]))
            if win or time.monotonic()-start>=budget: break
        epochs+=1
        nextpool.sort(key=lambda t:-t[0])
        pool=[t[1:] for t in nextpool[:7]]
        if not pool or epochs%6==0:
            # Restart at the original basis after random independent pivots.
            t,b,base=orig.copy(),b0.copy(),eye.copy()
            for _ in range(int(rng.integers(1,n+1))):
                j=int(rng.integers(n))
                avail=np.flatnonzero(t&eye[j])
                if not len(avail): continue
                s=int(rng.choice(avail))
                t=t^(((t&eye[j])!=0)*(t[s]^eye[j]))
                b[j],base[j]=coeff[s],orig[s]
            pool.append((t,b,base))
    print(name,"rank bound",n,"terms",len(orig),"distinct pivot bases",len(seen),
          "best checked",best,"EXACT WIN",win,flush=True)
    return win

a=(0,0)
b=(a,a)
c=(a,0)
examples=[
    ("cyclic333",cyclic((3,3,3)),37),("cyclic233",cyclic((2,3,3)),17),
    ("cyclic335",cyclic((3,3,5)),23),("cyclic223",cyclic((2,2,3)),13),
    ("balanced-four-leaf tree",tree(b),12),("comb-four",tree((c,0)),12),
    ("mixed-five",tree((a,c)),17),("comb-five",tree(((c,0),0)),15),
    ("balanced-eight",tree((b,b)),24),("mixed-six",tree((c,c)),22),
    ("mixed-seven",tree((b,c)),22)]
for name,inst,tm in examples:
    if search(name,inst,tm): break
```
