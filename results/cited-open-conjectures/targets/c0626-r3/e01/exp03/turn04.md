```python
from itertools import product
from collections import Counter
import numpy as np
import time

# q=M*(6*x+3). At X, pack an affine integer s*x+b as s*X+b.
# Keep intercepts small enough that every linear operation decodes exactly.
X = 10**8
def sb(v):
    a = np.asarray(v, dtype=np.int64)
    s = (a+X//2)//X
    return s,a-s*X

def run(mixed,M,budget,param=True):
    clock=time.monotonic()
    Z=6*X+3 if param else 1
    q=M*Z
    W=((1,2,4,5,7,1,-1),) if mixed else ((1,1,1,1,1),(1,-1,2,-2,3))
    n=len(W[0]); h=n+len(W)
    orders=[q]*5+([3,3] if mixed else [])
    K=5*q; L=10*q-(1 if mixed else 5)
    cap=np.tile(np.array([m-1 for m in orders]+[q-1]*len(W),dtype=np.int64),2)
    if not param:
        vals=list(range(1-q,q))
    else:
        vals=sorted({a*Z+c for a in range(-M,M+1)
                     for c in (range(-50,51) if a in (-M,0,M) else range(-4,5))
                     if abs(a*Z+c)<q})
    if mixed:
        ts=((v,) for v in vals)
    else:
        # Only a witness pool, not a purported enumeration of obstructions.
        inner=sorted({v for v in vals if (not param and abs(v)<=7)
                      or (param and (v%Z==0 or abs(v)<=4))})
        ts=sorted(set(product(vals,[0,1,-1])) | set(product([0,1,-1],vals))
                  | set(product(inner,inner)))
    rows=[]
    for T in ts:
        rs=[(-sum(t*w[j] for t,w in zip(T,W)))%m for j,m in enumerate(orders)]
        for b in product(*[(r,r-m) if r else (0,) for r,m in zip(rs,orders)]):
            d=b+T
            l=sum(map(abs,d))
            if l<=K and (K-l)%2==0:
                rows.append((l,d))
    rows.sort()
    ds=np.array([v for l,v in rows],dtype=np.int64)
    ls=np.array([l for l,v in rows],dtype=np.int64)
    need=np.c_[ds.clip(min=0),(-ds).clip(min=0)]
    # For |S|=L, top(P) = 2L - sum_i max(2A_i-d_i,2B_i+d_i).
    # If only the coordinatewise minima in 'need' are enforced, replacing
    # A,B by their box upper bounds in this formula is safe.
    xmin=0
    stat=Counter()
    def safe(v):
        if param:
            assert np.max(np.abs(sb(v)[1]),initial=0)<X//1000
    def cert(rhs,vec=()):
        nonlocal xmin
        if not param: return
        s,b=sb(rhs); a,c=sb(vec)
        assert s>=np.abs(a).sum()
        if s*xmin+b>=np.abs(a*xmin+c).sum(): return
        low,high=xmin,X
        assert s*X+b>=np.abs(a*X+c).sum()
        while high-low>1:
            mid=(low+high)//2
            if s*mid+b>=np.abs(a*mid+c).sum(): high=mid
            else: low=mid
        xmin=high
    checked=set()
    def relation(i):
        if not param or i in checked: return
        checked.add(i)
        d=ds[i]; s,b=sb(d)
        for j,m in enumerate(orders):
            ss=s[j]+sum(s[n+k]*w[j] for k,w in enumerate(W))
            bb=b[j]+sum(b[n+k]*w[j] for k,w in enumerate(W))
            if m==q:
                sq,bq=sb(q)
                assert ss%sq==0 and bb==ss//sq*bq
            else: assert ss%m==bb%m==0
        assert (s.sum()-sb(K)[0])%2==(b.sum()-sb(K)[1])%2==0
        cert(K,d)
    class Stop(Exception): pass
    cuts=sorted({min(k,len(rows)) for k in (64,512,4096,len(rows))})
    def visit(lo,U,depth):
        stat['boxes']+=1
        if depth>150 or time.monotonic()-clock>budget:
            raise Stop(('depth' if depth>150 else 'time',depth))
        safe(lo);safe(U)
        U=np.minimum(U,lo+L-int(lo.sum()))
        r=int(U.sum())-L
        if r<0: cert(-r-1); return
        lo=np.maximum(lo,U-r)
        if lo.sum()>L: cert(int(lo.sum())-L-1); return
        bad=np.flatnonzero(lo>U)
        if len(bad): cert(lo[bad[0]]-U[bad[0]]-1); return
        safe(lo);safe(U)
        delta=U[:h]-U[h:]
        begin=0
        candidate=None; best=1e100
        for end in cuts:
            req=need[begin:end]
            ok=np.all(req<=U,axis=1)
            dist=np.abs(ds[begin:end]-delta).sum(axis=1)
            ix=np.flatnonzero(ok & (dist<=L-r-K))
            if len(ix):
                ww=req[ix]
                active=ww>lo
                cost=U-ww+1
                scores=np.where(active,np.exp2(-cost/(q/16)),0).sum(axis=1)
                j=np.argmin(scores)
                if scores[j]<best:
                    best=scores[j]; candidate=begin+int(ix[j])
                # Do not settle for a cut which only shaves a few terms
                # while a fractional-sized cut may exist in the full pool.
                if best<0.24: break
            begin=end
        if candidate is None:
            # Try to fit an actual subsequence to an interior floor of U.
            # A single padded witness closes its entire upper orthant.
            chosen=None
            for scale in (4,8,16,32,64,128,None):
                margin=(max(1,M//scale)*Z if param else max(1,q//scale)) if scale else 0
                P=np.maximum(lo,U-margin)
                ok=np.all(need<=P,axis=1)
                dist=np.abs(ds-(P[:h]-P[h:])).sum(axis=1)
                ix=np.flatnonzero(ok & (dist<=int(P.sum())-K))
                if len(ix):
                    chosen=int(ix[0]);break
            if chosen is None:
                raise Stop(('pool misses box',depth,
                            [(sb(v)[0].tolist(),sb(v)[1].tolist()) for v in (lo,U)]))
            i=chosen
            w=need[i].copy()
            k=(K-int(ls[i]))//2
            a=np.minimum(P[:h]-w[:h],P[h:]-w[h:])
            for j in np.argsort(-a):
                y=min(int(a[j]),k);w[j]+=y;w[h+j]+=y;k-=y
            assert k==0
            relation(i)
            if param:
                safe(w)
                for z in w: cert(z)
                assert sb(int(w.sum()))==sb(K)
                for j in range(h): assert sb(w[j]-w[h+j])==sb(ds[i,j])
            stat['padded']+=1
        else:
            i=candidate;d=ds[i];w=need[i]
            relation(i)
            cert(L-r-K,d-delta)
            if param:
                for z in np.r_[w[:h]-d,w[h:]+d]: cert(z)
            stat['robust']+=1
        lo=lo.copy()
        for j in np.flatnonzero(w<=lo): cert(lo[j]-w[j])
        for j in sorted(np.flatnonzero(w>lo),key=lambda j:int(U[j]-w[j])):
            V=U.copy();V[j]=w[j]-1
            visit(lo,V,depth+1)
            lo[j]=w[j]
            if lo.sum()>L:
                cert(int(lo.sum())-L-1);break
    print('start',('mixed' if mixed else 'two'),'M',M,'param',param,'rows',len(rows),flush=True)
    try:
        visit(cap*0,cap,0)
        print('EXHAUSTIVE COVER',('q='+str(M)+'*(6x+3), x>='+str(xmin) if param else 'q='+str(q)),
              dict(stat),'seconds',round(time.monotonic()-clock,2),flush=True)
    except Stop as e:
        print('INCOMPLETE',e.args[0],dict(stat),'partial xmin',xmin,flush=True)

run(True,27,70)
run(True,81,75)
run(False,81,48,False)
run(False,9,65)
```
