```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
import sympy as sp
from functools import lru_cache
from bisect import bisect_right
from math import comb, isqrt
from time import monotonic

start = monotonic()
S = 1 << 96
leaf = ()
arm = (leaf,)

def star(k): return (leaf,)*k
def hand(a,d):
    assert d >= 0
    for _ in range(d): a = (a,)
    return a
def join(a,j): return tuple(sorted(a+(j,)))
def comet(n,k): return join(star(k),hand(star(k),n-2*k-2))
def sites(a,p=()):
    if p and a: yield p,a
    for i,c in enumerate(a):
        if not i or c!=a[i-1]: yield from sites(c,p+(i,))
def replace(a,p,v):
    if not p: return v
    i=p[0]
    return tuple(sorted(a[:i]+(replace(a[i],p[1:],v),)+a[i+1:]))
def tuned(a,p,v,b,t):
    return replace(a,p,tuple(sorted(v+star(b-2*t)+(arm,)*t)))
@lru_cache(maxsize=20000)
def size(a): return 1+sum(map(size,a))
def adj(a):
    g=[[]]
    def f(i,z):
        for c in z:
            j=len(g); g.append([i]); g[i].append(j); f(j,c)
    f(0,a)
    return g
def eig(a,loop=False):
    g=adj(a); m=np.zeros((len(g),len(g)))
    for i,ns in enumerate(g): m[i,ns]=1
    if loop: m[0,0]=1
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
@lru_cache(maxsize=65000)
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
    c=co(p,0,96); e=co(p,1,96); x=int(seed*seed*S)
    for _ in range(12):
        f=val(c,x); df=val(e,x)
        if not df: break
        dx=f//df; x-=dx
        if abs(dx)<=1: break
    lo,hi=x-2,x+2
    fine=(lo>0 and k==1 and above(p,(lo>>90)-1,6)==1
          and val(c,lo)<0 and val(c,hi)>0)
    if not fine and not (lo>=0 and above(p,lo,96)>=k and above(p,hi,96)<k):
        lo,hi=0,(2+sum(map(abs,p)))*S
    while hi-lo>1:
        m=(lo+hi)//2
        if above(p,m,96)>=k: lo=m
        else: hi=m
    return isqrt(lo*S),isqrt(hi*S)+1
rboxes={}
def rb(a):
    p=pd(a)[0]
    if p not in rboxes: rboxes[p]=iso(p,1,eig(a)[-1])
    return rboxes[p]
@lru_cache(maxsize=3000)
def gap(a):
    p=pd(a)[0]; e=eig(a)
    A=iso(p,1,e[-1]); J=iso(p,2,e[-2])
    return A[0]-J[1],A[1]-J[0]
def gcd(p,q):
    y=sp.Symbol("y")
    poly=lambda z:sp.Poly.from_list(list(z),y,domain=sp.ZZ)
    return tuple(map(int,sp.gcd(poly(p),poly(q)).all_coeffs()))
def compare(a,j):
    l,u=rb(a); L,U=rb(j)
    if u<L: return -1
    if U<l: return 1
    p,q=pd(a)[0],pd(j)[0]
    if p!=q:
        f=gcd(p,q); lo=min(l,L)**2//S-2; hi=max(u,U)**2//S+2
        assert above(p,lo,96)==above(q,lo,96)==1
        assert above(f,lo,96)>above(f,hi,96)
    return 0
def ev(pair,x):
    p,d=pair; y=x*x; m=max(len(p),len(d))
    return (val(co(p,0,192),y)*y**(m-len(p)),
            val(co(d,0,192),y)*y**(m-len(d)))

# Explicit finite resonance, checked also after changing both handle lengths.
A=hand(tuple(sorted((arm,star(6)))),8)
W=hand(tuple(sorted((leaf,hand(star(2),3)))),4)
site=(0,)*4+(1,0)
v=dict(sites(W))[site]
J=tuned(W,site,v,5,0)
assert size(A)==18 and size(W)==12 and size(J)==17
assert compare(A,W)>0 and compare(A,J)==0
print("FINITE MATCH: gcd(y), r interval *2^96, untuned radius interval, joined gaps t=0,1,2:",
      gcd(pd(A)[0],pd(J)[0]),rb(A),rb(W),
      [gap(join(A,tuned(W,site,v,5,t))) for t in range(3)],flush=True)
AA,JJ=hand(A,1),hand(J,1)
print("after extending both handles by one: sign rho(A+)-rho(J+), both boxes",
      compare(AA,JJ),rb(AA),rb(JJ),flush=True)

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
heads=[(s,a) for s in by for a in by[s] if len(a)!=1]
assert len(heads)==719

# Which original directed tunings are possible? Try BOTH orientations of
# EVERY edge, every reversible decoration, all positive handle lengths.
def possible_heads(a):
    d=0
    while len(a)==1:
        d+=1; a=a[0]
        if 5<=size(a)<=10: yield d,a
def member(T):
    g=adj(T)
    @lru_cache(None)
    def enc(i,p): return tuple(sorted(enc(j,i) for j in g[i] if j!=p))
    for i,ns in enumerate(g):
        for j in ns:
            A,J=enc(i,j),enc(j,i)
            ah=list(possible_heads(A))
            if not ah or rb(A)[0]<=2*S: continue
            for p,v in sites(J):
                for b in range(2,6):
                    for t in range(b//2+1):
                        l=b-2*t
                        if v.count(leaf)<l or v.count(arm)<t: continue
                        cs=list(v)
                        for _ in range(l): cs.remove(leaf)
                        for _ in range(t): cs.remove(arm)
                        if not cs: continue
                        W=replace(J,p,tuple(cs)); wh=list(possible_heads(W))
                        if wh and compare(A,W)>0:
                            return size(A),ah[-1],wh[-1],p,b,t,rb(A),rb(W)
    return None

def sym(n,j):
    a=tuple(sorted(star(j)+(arm,)))
    return join(a,hand(a,n-2*j-6))
def central(n,j,d):
    ell=n-2-2*j
    v=tuple(sorted((hand(star(j),d-1),arm)))
    return join(star(j),hand(v,ell-2-d))

# Independently identify each symmetric incumbent and its eligibility.
# Compare the middle-arm incumbent used by the earlier all-splits batch.
params={}; cross=[]
for n in range(35,61):
    prev=sorted((gap(sym(n,j)),j) for j in range(2,8))
    (g,j),(g2,j2)=prev[:2]
    assert g[1]<g2[0] and member(canon(sym(n,j))) is not None
    mids=[]
    for k in (7,8,9):
        ell=n-2-2*k
        for d in {(ell-1)//2,ell//2}: mids.append((gap(central(n,k,d)),k,d))
    mid,k,d=min(mids)
    if mid[1]<g[0]: cross.append((n,k,d))
    else: assert g[1]<mid[0]
    params[n]=g,j
print("leaves per symmetric head at orders 35..60:",[params[n][1] for n in range(35,61)],
      "strictly better middle-arm incumbents (n,k,d):",cross,flush=True)

def sweep(n,m):
    h=n-m
    assert h>=10 and m-10-5>=1 and h+1<=(n-5)//2
    gs=[gap(comet(n,k)) for k in range((n-2)//2+1)]
    kw=min(range(len(gs)),key=lambda i:gs[i][1]); G=gs[kw]
    assert all(G[1]<g[0] for i,g in enumerate(gs) if i!=kw)
    cs={canon(comet(n,k)) for k in range(len(gs))}
    ib,j=params[n]; U=ib[1]; known=canon(sym(n,j))
    arr=[]
    for s,a in heads:
        A=hand(a,h-s); ap=pd(A); l,u=rb(A)
        ext,_=rb(hand(A,m-5-10+1))
        assert ext>u+U
        x=max(u+1,int((eig(A,True)[-1]+1.e-13)*S))
        p,d=ev(ap,x)
        cap=x if x*p>S*d else u+S+1
        arr.append((ext,A,ap,cap,u))
    arr.sort(); low=[z[0] for z in arr]
    seen=set(); exact={}; nr=0
    for s,w in heads:
        for b in range(2,6):
            W=hand(w,m-b-s)
            for path,v in sites(W):
                for t in range(b//2+1):
                    J=tuned(W,path,v,b,t)
                    if J in seen: continue
                    seen.add(J)
                    jp=pd(J); jl,ju=rb(J); hi=ju+U+1; lo=jl-U-1
                    Q,E=ev(jp,hi)
                    if hi*hi*Q<S*S*E: continue
                    end=bisect_right(low,hi)
                    if not end: continue
                    q,e=ev(jp,lo)
                    reg=q<0 and lo*q<S*e and above(jp[0],lo*lo,192)==1
                    for ext,A,ap,cap,au in arr[:end]:
                        if reg and cap<lo: continue
                        nr+=1
                        p,d=ev(ap,hi)
                        assert p>0
                        if hi*hi*p*Q<S*S*d*E: continue
                        polynomial=edge(mul(ap[0],jp[0]),mul(ap[1],jp[1]))
                        if above(polynomial,lo*lo,192)<2: continue
                        T=join(A,J); c=canon(T)
                        if c not in exact: exact[c]=gap(T)
    assert known in exact
    non=sorted((g,c) for c,g in exact.items() if c not in cs)
    target=next((g,c) for g,c in non if member(c) is not None)
    best,c=target
    assert all(best[1]<g[0] or best==g or member(z) is None for g,z in non)
    assert best[0]>G[1]
    print("ORDER",n,"recut h",h,"pairs",len(heads)*len(seen),"joined tests",nr,
          "distinct isolated",len(exact),"comet winner",kw,"G *2^96",G,
          "least unrestricted noncomet",non[0][0],"least originally eligible",best,
          "eligible ratio *10^6",(best[0]*10**6//G[1],-(-best[1]*10**6//G[0])),
          "equals symmetric incumbent",c==known,"strictly better but ineligible graphs",
          sum(g[1]<best[0] for g,z in non),"witness directed cut",member(c),
          "elapsed",round(monotonic()-start,1),flush=True)

sweep(40,25)
for n in sorted({z[0] for z in cross}):
    m=34 if n>=52 else (29 if n>=44 else 25)
    sweep(n,m)
```
