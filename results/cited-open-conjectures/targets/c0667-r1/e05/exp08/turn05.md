```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
from functools import lru_cache
from bisect import bisect_left
from math import comb, isqrt
from collections import Counter
from time import monotonic
import numpy as np

# Reduce any unary prefix of a head into its handle. Include the small
# reduced heads too, so leaf-rooted original heads of orders 5--10 are covered.
by = {1:[()]}
for size in range(2,11):
    choices = [(s,a) for s in range(1,size) for a in by[s]]
    def parts(m,i):
        if not m:
            yield ()
            return
        for j in range(i,len(choices)):
            s,a=choices[j]
            if s>m: break
            for z in parts(m-s,j): yield (a,)+z
    by[size]=sorted(tuple(sorted(z)) for z in parts(size-1,0))
heads=[(s,a) for s in by for a in by[s] if len(a)!=1]
def handle(a,d):
    assert d>=0
    for _ in range(d): a=(a,)
    return a
def sites(a,p=()):
    if p and a: yield p
    for i,c in enumerate(a):
        if i==0 or c!=a[i-1]: yield from sites(c,p+(i,))
def tune(a,p,b,t):
    if not p: return tuple(sorted(a+((),)*(b-2*t)+(((),),)*t))
    i=p[0]
    return tuple(sorted(a[:i]+(tune(a[i],p[1:],b,t),)+a[i+1:]))
def join(a,j): return tuple(sorted(a+(j,)))
def comet(n,k): return join(((),)*k,handle(((),)*k,n-2*k-2))
def adj(a):
    g=[[]]
    def f(i,z):
        for c in z:
            j=len(g); g.append([i]); g[i].append(j); f(j,c)
    f(0,a)
    return g
def eig(a):
    g=adj(a); m=np.zeros((len(g),len(g)))
    for i,ns in enumerate(g): m[i,ns]=1
    return np.linalg.eigvalsh(m)
def canon(a):
    g=adj(a); deg=list(map(len,g)); rem=len(g)
    q=[i for i,d in enumerate(deg) if d==1]
    while rem>2:
        rem-=len(q); nxt=[]
        for i in q:
            for j in g[i]:
                deg[j]-=1
                if deg[j]==1: nxt.append(j)
        q=nxt
    def f(i,p): return tuple(sorted(f(j,i) for j in g[i] if j!=p))
    return min(f(i,-1) for i in q)

B=96; S=1<<B
def mul(a,b):
    if len(a)==1: return b
    if len(b)==1: return a
    z=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b): z[i+j]+=v*w
    return tuple(z)
def edge(a,b):
    z=list(a)+[0]*max(0,len(b)+1-len(a))
    for j,c in enumerate(b,1): z[j]-=c
    while not z[-1]: z.pop()
    return tuple(z)
@lru_cache(maxsize=60000)
def pd(a):
    p=d=(1,)
    for c in a:
        q,e=pd(c); p,d=edge(mul(p,q),mul(d,e)),mul(d,q)
    return p,d
def val(c,x):
    z=c[0]
    for b in c[1:]: z=z*x+b
    return z
@lru_cache(maxsize=24000)
def co(p,j,b):
    m=len(p)-1
    return tuple(v*comb(m-i,j)<<(b*i) for i,v in enumerate(p[:m-j+1]))
def above(p,x,b):
    last=1; v=0
    for j in range(len(p)-2,-1,-1):
        a=val(co(p,j,b),x)
        if a:
            sg=1 if a>0 else -1
            v+=sg!=last; last=sg
    return v
def iso(p,k,seed):
    c=co(p,0,B); e=co(p,1,B); x=int(seed*seed*S)
    for _ in range(12):
        f=val(c,x); df=val(e,x)
        if not df: break
        dx=f//df; x-=dx
        if abs(dx)<=1: break
    lo,hi=x-2,x+2
    fine=(lo>0 and k==1 and above(p,(lo>>90)-1,6)==1
          and val(c,lo)<0 and val(c,hi)>0)
    if not fine: fine=lo>=0 and above(p,lo,B)>=k and above(p,hi,B)<k
    if not fine: lo,hi=0,(2+sum(map(abs,p)))*S
    while hi-lo>1:
        m=(lo+hi)//2
        if above(p,m,B)>=k: lo=m
        else: hi=m
    return isqrt(lo*S),isqrt(hi*S)+1
rboxes={}
def rb(a):
    p=pd(a)[0]
    if p not in rboxes: rboxes[p]=iso(p,1,eig(a)[-1])
    return rboxes[p]
def gap(a):
    p=pd(a)[0]; e=eig(a)
    A=iso(p,1,e[-1]); J=iso(p,2,e[-2])
    return A[0]-J[1],A[1]-J[0]

@lru_cache(maxsize=16000)
def ev(pair,x):
    # Resolvent at x/S equals S*d/(x*p).
    p,d=pair; y=x*x; m=max(len(p),len(d))
    return (val(co(p,0,2*B),y)*y**(m-len(p)),
            val(co(d,0,2*B),y)*y**(m-len(d)))
def sweep(n):
    # One cut suffices for ALL positive handle splits, even off center.
    # For a bridge-interior site v, the two sides beyond v have orders
    # summing to n-b-1, so the larger has at least h+1 vertices. Recut
    # h vertices from that end, leaving v strictly inside the tuned limb.
    # For a site inside a head, recut h vertices from the opposite end.
    h=(n-5)//2-1
    assert h>10 and n-h-5-10>=1
    gs=[gap(comet(n,k)) for k in range((n-2)//2+1)]
    kw=min(range(len(gs)),key=lambda k:gs[k][1]); G=gs[kw]
    assert all(G[1]<g[0] for k,g in enumerate(gs) if k!=kw)
    cs={canon(comet(n,k)):k for k in range(len(gs))}
    trials=[]
    for m in range(2,8):
        a=((),)*m+(((),),)
        trials.append((gap(join(a,handle(a,n-2*(m+3)))),m))
    (il,U),im=min(trials)
    known=canon(join(((),)*im+(((),),),handle(((),)*im+(((),),),n-2*(im+3))))
    assert known not in cs
    def viable(pair,H):
        x=H+U+1; p,d=ev(pair,x)
        assert p>0
        return x*x*p>=S*S*d
    def loopcap(pair,H):
        delta=U+1
        while delta<S:
            x=H+delta; p,d=ev(pair,x)
            if x*p>S*d: return x
            delta*=8
        return H+S+1
    def secondok(pair,L):
        x=L-U-1; p,d=ev(pair,x)
        return p<0 and x*p<S*d and above(pair[0],x*x,2*B)==1
    st=Counter(); strong=[]
    for s,a in heads:
        A=handle(a,h-s); pr=pd(A); l,u=rb(A)
        assert u-l<=3
        strong.append((A,pr,l,u,loopcap(pr,u),viable(pr,u),secondok(pr,l)))
    good=sorted((z[2],i) for i,z in enumerate(strong) if z[5])
    gl=[x for x,i in good]
    loops=sorted((z[4],i) for i,z in enumerate(strong)); ul=[x for x,i in loops]
    seen=set(); exact={}
    for iw,(s,w) in enumerate(heads):
        for b in range(2,6):
            W=handle(w,n-h-b-s)
            for site in sites(W):
                for t in range(b//2+1):
                    J=tune(W,site,b,t)
                    if J in seen: continue
                    seen.add(J)
                    jp=pd(J); jl,ju=rb(J)
                    pool=set()
                    idx=bisect_left(gl,jl-3)
                    if idx<len(good):
                        cap=loopcap(jp,ju)
                        for _,i in good[idx:]:
                            if strong[i][2]<=cap+U+1 or not strong[i][6]: pool.add(i)
                    if viable(jp,ju):
                        st["viable tuned-high"]+=1
                        idx=bisect_left(ul,jl-U-1) if secondok(jp,jl) else 0
                        for _,i in loops[idx:]:
                            if strong[i][2]<=ju: pool.add(i)
                    for i in pool:
                        A,ap,al,au,*_=strong[i]
                        x=max(au,ju)+U+1
                        p,d=ev(ap,x); q,e=ev(jp,x)
                        st["joined tests"]+=1
                        if x*x*p*q < S*S*d*e: continue
                        x=max(jl,al)-U-1
                        p,d=ev(ap,x); q,e=ev(jp,x)
                        det=x*x*p*q-S*S*d*e
                        if p*q*det:
                            # Schur elimination of A changes xI-J by the
                            # rank-one perturbation -G_A(x)e e^T.
                            ka=0 if x>au else above(ap[0],x*x,2*B)
                            kj=0 if x>ju else above(jp[0],x*x,2*B)
                            change=0 if (det>0)==(p*q>0) else (1 if d*p>0 else -1)
                            count=ka+kj+change
                        else:
                            P=edge(mul(ap[0],jp[0]),mul(ap[1],jp[1]))
                            count=above(P,x*x,2*B)
                        if count<2: continue
                        T=join(A,J); c=canon(T)
                        if c not in exact: exact[c]=(gap(T),(heads[i],heads[iw],b,site,t))
    assert known in exact
    non=sorted((g,key,c) for c,(g,key) in exact.items() if c not in cs)
    best,key,code=non[0]
    assert all(best[1]<g[0] or best==g for g,_,_ in non)
    assert best[0]>G[1],("potential counterexample",n,key,best,G)
    print("ALL SPLITS n,h,k",n,h,kw,"heads",len(heads),"tuned",len(seen),
          "pairs",len(heads)*len(seen),"viable strong-high",len(good),
          "tests",dict(st),"isolated graphs",len(exact),
          "surviving comet ks",sorted(cs[c] for c in exact if c in cs),
          "G*2^96",G,flush=True)
    print("least noncomet gap*2^96",best,"ratio*10^6",
          (best[0]*10**6//G[1],-(-best[1]*10**6//G[0])),
          "parameters",key,"is symmetric two-edge-arm incumbent",code==known,
          "incumbent leaves/head",im,"seconds",round(monotonic()-start,1),flush=True)

start=monotonic()
for n in (35,48,60,36,39,40):
    if monotonic()-start>210: break
    sweep(n)
```
