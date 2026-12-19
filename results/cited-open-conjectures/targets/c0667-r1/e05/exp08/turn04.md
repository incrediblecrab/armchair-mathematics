```python
import os
for v in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[v]="1"
import numpy as np
from functools import lru_cache
from collections import Counter
from bisect import bisect_left,bisect_right
from math import comb,isqrt
from time import monotonic

# All-pair test: do not assume the designated joining edge is nodal.
B=96; S=1<<B; start=monotonic()
by={1:[()]}
for n in range(2,11):
    choices=[(j,a) for j in range(1,n) for a in by[j]]
    def gen(m,i):
        if not m:
            yield ()
            return
        for k in range(i,len(choices)):
            j,a=choices[k]
            if j>m: break
            for z in gen(m-j,k): yield (a,)+z
    by[n]=sorted(tuple(sorted(z)) for z in gen(n-1,0))
heads=[(j,a) for j in range(5,11) for a in by[j] if len(a)>=2]
assert len(heads)==715
def hand(a,d):
    assert d>=0
    for _ in range(d): a=(a,)
    return a
def sites(a,p=()):
    if p and a: yield p
    for i,c in enumerate(a):
        if not i or c!=a[i-1]: yield from sites(c,p+(i,))
def tune(a,p,b,t):
    if not p: return tuple(sorted(a+((),)*(b-2*t)+(((),),)*t))
    i=p[0]
    return tuple(sorted(a[:i]+(tune(a[i],p[1:],b,t),)+a[i+1:]))
def comet(n,k): return tuple(sorted(((),)*k+(hand(((),)*k,n-2*k-2),)))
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
    g=adj(a); d=list(map(len,g)); rem=len(g)
    q=[i for i,x in enumerate(d) if x==1]
    while rem>2:
        rem-=len(q); nq=[]
        for i in q:
            for j in g[i]:
                d[j]-=1
                if d[j]==1: nq.append(j)
        q=nq
    def f(i,p): return tuple(sorted(f(j,i) for j in g[i] if j!=p))
    return min(f(i,-1) for i in q)
def mul(a,b):
    if len(a)==1: return b
    if len(b)==1: return a
    z=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b): z[i+j]+=v*w
    return tuple(z)
def edge(a,b):
    z=list(a)+[0]*max(0,len(b)+1-len(a))
    for j,w in enumerate(b,1): z[j]-=w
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
@lru_cache(maxsize=16000)
def co(p,j,b):
    m=len(p)-1
    return tuple((v*comb(m-i,j))<<(b*i) for i,v in enumerate(p[:m-j+1]))
def above(p,x,b):
    last=1; v=0
    for j in range(len(p)-2,-1,-1):
        a=val(co(p,j,b),x)
        if a:
            sg=1 if a>0 else -1
            v+=sg!=last; last=sg
    return v
def iso(p,k,seed):
    x=int(seed*seed*S); c=co(p,0,B); e=co(p,1,B)
    for _ in range(14):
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
rbox={}
def rb(a):
    p=pd(a)[0]
    if p not in rbox: rbox[p]=iso(p,1,eig(a)[-1])
    return rbox[p]
def gap(a):
    p=pd(a)[0]; e=eig(a)
    A=iso(p,1,e[-1]); D=iso(p,2,e[-2])
    return A[0]-D[1],A[1]-D[0]

def evalpd(pair,x):
    # Return normalized P,D with x-coordinate X=x/S:
    # D_actual/P_actual = S*d/(x*p), with no division.
    p,d=pair; y=x*x; m=max(len(p),len(d))
    return (val(co(p,0,2*B),y)*y**(m-len(p)),
            val(co(d,0,2*B),y)*y**(m-len(d)))

def sweep(n,hs):
    gs=[gap(comet(n,k)) for k in range((n-2)//2+1)]
    k=min(range(len(gs)),key=lambda i:gs[i][1]); G=gs[k]; U=G[1]
    assert all(G[1]<z[0] for i,z in enumerate(gs) if i!=k)
    winner=canon(comet(n,k))
    @lru_cache(maxsize=60000)
    def high(pair,L,H):
        # If H is the actual higher limb, lambda_2(T)<=rho(H).
        # Adding one leaf at the joining tip gives an induced subtree.
        x=H+U+1; p,d=evalpd(pair,x)
        assert p>0
        if x*x*p<S*S*d: return False
        return True
    @lru_cache(maxsize=12000)
    def second_ok(pair,L):
        # rank-one positive update by a unit loop at the tip.
        x=L-U-1
        if x<=0: return False
        p,d=evalpd(pair,x)
        return p<0 and x*p-S*d<0 and above(pair[0],x*x,2*B)==1
    @lru_cache(maxsize=60000)
    def loop_upper(pair,H):
        # rho(A+e_tip e_tip^T)<x/S iff x/S>rho(A) and P-D>0.
        delta=U+1
        while delta<S:
            x=H+delta; p,d=evalpd(pair,x)
            if x*p>S*d: return x
            delta*=16
        return H+S+1
    for h in hs:
        st=Counter(); strong=[]
        for ia,(sz,a) in enumerate(heads):
            if sz>=h: continue
            A=hand(a,h-sz); L,H=rb(A)
            if L<=2*S and above(pd(A)[0],4,0)==0: continue
            pr=pd(A)
            strong.append((ia,A,pr,L,H,loop_upper(pr,H)))
        good=sorted((z[3],i) for i,z in enumerate(strong) if high(z[2],z[3],z[4]))
        gl=[q for q,i in good]
        loops=sorted((z[5],i) for i,z in enumerate(strong))
        ul=[q for q,i in loops]
        st['strong heads']=len(strong); st['viable strong-high']=len(good)
        unique={}
        for iw,(sz,w) in enumerate(heads):
            for b in range(2,6):
                d=n-h-b-sz
                if d<1: continue
                W=hand(w,d)
                for site in sites(W):
                    for t in range(b//2+1):
                        J=tune(W,site,b,t)
                        unique.setdefault(J,(iw,b,site,t))
                        st['tuned presentations']+=1
        st['distinct tuned rooted limbs']=len(unique)
        st['distinct rooted pairs']=len(unique)*len(strong)
        near={}; witness={}
        for J,key in unique.items():
            pair=pd(J); L,H=rb(J)
            pool=set()
            # L<=rho<=H, in units of 2^-96. Either orientation can be higher.
            idx=bisect_left(gl,L-3)
            if idx<len(good):
                cap=loop_upper(pair,H)
                for _,i in good[idx:]:
                    _,A,ap,al,au,_=strong[i]
                    if al<=cap+U+1 or not second_ok(ap,al): pool.add(i)
            if high(pair,L,H):
                st['viable tuned-high']+=1
                idx=bisect_left(ul,L-U-1) if second_ok(pair,L) else 0
                for _,i in loops[idx:]:
                    if strong[i][3]<=H: pool.add(i)
            # Justification of cap: A_T <= (A_H+ee') direct-sum (A_J+ff').
            # If one block has <=1 eigenvalue above x, the other needs >=1
            # to allow lambda_2(T)>x. No spectral-center assumption.
            for i in pool:
                ia,A,ap,al,au,_=strong[i]
                lo=max(al,L)-U-1; hi=max(au,H)+U+1
                P=edge(mul(ap[0],pair[0]),mul(ap[1],pair[1]))
                st['full joined rank tests']+=1
                if above(P,hi*hi,2*B)>0 or above(P,lo*lo,2*B)<2: continue
                T=tuple(sorted(A+(J,))); c=canon(T)
                if c not in near: near[c]=gap(T); witness[c]=(ia,key)
        assert all(g[0]>G[1] or c==winner for c,g in near.items()),[(g,witness[c]) for c,g in near.items() if g[0]<=G[1] and c!=winner]
        print("n,h",n,h,"winner k",k,"G*2^96",G,"counts",dict(st),
              "rank survivors distinct",len(near),"winning comet present",winner in near,
              "other survivors",sorted((g,witness[c]) for c,g in near.items() if c!=winner)[:2],
              "elapsed",round(monotonic()-start,1),flush=True)
    high.cache_clear(); loop_upper.cache_clear(); second_ok.cache_clear()

for n,hs in [(35,[17,18]),(48,[24]),(60,[30]),(39,[19,20]),(36,[17,18,19]),(40,[19,20,21])]:
    if monotonic()-start>215: break
    sweep(n,hs)
```
