```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
import sympy as sp
from functools import lru_cache
from collections import Counter
from bisect import bisect_left, bisect_right
from math import comb, isqrt
from time import monotonic

# Self-contained: no files or interpreter state from earlier runs.
S = 1 << 96
clock = monotonic()
by = {1: [()]}
for n in range(2, 11):
    choices = [(s, a) for s in range(1, n) for a in by[s]]
    def parts(rem, j):
        if not rem:
            yield ()
            return
        for i in range(j, len(choices)):
            s, a = choices[i]
            if s > rem: break
            for z in parts(rem-s, i):
                yield (a,) + z
    by[n] = sorted(tuple(sorted(z)) for z in parts(n-1, 0))
HEAD = [(s,a) for s in range(5,11) for a in by[s] if len(a)>=2]
assert len(HEAD)==715

def handle(a,d):
    assert d>=0
    for _ in range(d): a=(a,)
    return a

def sites(a,p=()):
    if p and a: yield p
    for i,c in enumerate(a):
        if not i or c!=a[i-1]:
            yield from sites(c,p+(i,))

def tune(w,p,b,t):
    if not p: return tuple(sorted(w+((),)*(b-2*t)+(((),),)*t))
    i=p[0]
    return tuple(sorted(w[:i]+(tune(w[i],p[1:],b,t),)+w[i+1:]))

def join(a,j): return tuple(sorted(a+(j,)))
def comet(n,k): return tuple(sorted(((),)*k+(handle(((),)*k,n-2*k-2),)))

def adj(a):
    g=[[]]
    def visit(t,i):
        for u in t:
            j=len(g); g.append([i]); g[i].append(j); visit(u,j)
    visit(a,0)
    return g

def eig(a):
    g=adj(a); m=np.zeros((len(g),len(g)))
    for i,ns in enumerate(g): m[i,ns]=1
    return np.linalg.eigvalsh(m)

def canon(a):
    g=adj(a); d=list(map(len,g)); rem=len(g)
    q=[i for i,z in enumerate(d) if z==1]
    while rem>2:
        rem-=len(q); nxt=[]
        for i in q:
            for j in g[i]:
                d[j]-=1
                if d[j]==1: nxt.append(j)
        q=nxt
    def enc(i,p): return tuple(sorted(enc(j,i) for j in g[i] if j!=p))
    return min(enc(i,-1) for i in q)

def mul(a,b):
    if len(a)==1: return b
    if len(b)==1: return a
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): z[i+j]+=x*y
    return tuple(z)

def edge(a,b):
    z=list(a)+[0]*max(0,len(b)+1-len(a))
    for j,c in enumerate(b,1): z[j]-=c
    while not z[-1]: z.pop()
    return tuple(z)

@lru_cache(maxsize=48000)
def pd(a):
    p=d=(1,)
    for ch in a:
        q,e=pd(ch)
        p,d=edge(mul(p,q),mul(d,e)),mul(d,q)
    return p,d

# If p encodes signed matching counts, its monic polynomial in y=x^2
# has precisely the positive squared adjacency eigenvalues, with multiplicity.
C=[[comb(i,j) for j in range(i+1)] for i in range(64)]
def coeff(p,j,bits):
    m=len(p)-1
    return tuple((p[i]*C[m-i][j]) << (bits*i) for i in range(m-j+1))
def val(c,x):
    z=c[0]
    for b in c[1:]: z=z*x+b
    return z
def above(p,x,bits):
    # Shifted Descartes variations are exact because all roots are real.
    last=1; v=0
    for j in range(len(p)-2,-1,-1):
        a=val(coeff(p,j,bits),x)
        if a:
            sg=1 if a>0 else -1
            v+=sg!=last
            last=sg
    return v

def isolate(p,k,seed):
    c=coeff(p,0,96); e=coeff(p,1,96)
    x=int(seed*seed*S)
    for _ in range(10):
        f=val(c,x); df=val(e,x)
        if not df: break
        dx=f//df; x-=dx
        if abs(dx)<=1: break
    lo,hi=x-2,x+2
    fine=False
    if k==1 and lo>0:
        q=(lo>>90)-1
        # A cheap exact rank certificate; only the Perron root can cross.
        fine=(above(p,q,6)==1 and val(c,lo)<=0 and val(c,hi)>0)
        if fine and val(c,lo)==0:
            z=isqrt(lo*S)
            return z,z+1
    if not fine:
        fine=lo>=0 and above(p,lo,96)>=k and above(p,hi,96)<k
    if not fine:
        lo,hi=0,(2+sum(abs(x) for x in p))*S
    while hi-lo>1:
        m=(lo+hi)//2
        if above(p,m,96)>=k: lo=m
        else: hi=m
    return isqrt(lo*S),isqrt(hi*S)+1

rboxes={}
def rb(a):
    p=pd(a)[0]
    if p not in rboxes:
        rboxes[p]=isolate(p,1,eig(a)[-1])
    return rboxes[p]

def gap(a):
    p=pd(a)[0]; e=eig(a)
    A=isolate(p,1,e[-1]); B=isolate(p,2,e[-2])
    return A[0]-B[1],A[1]-B[0]

Y=sp.Symbol("y")
def gcdpoly(p,q):
    f=lambda z:sp.Poly.from_list(list(z),Y,domain=sp.ZZ)
    return tuple(map(int,sp.gcd(f(p),f(q)).all_coeffs()))

def cmp(a,b):
    A,B=rb(a),rb(b)
    if A[1]<B[0]: return -1
    if B[1]<A[0]: return 1
    p,q=pd(a)[0],pd(b)[0]
    if p==q: return 0
    h=gcdpoly(p,q)
    lo=min(A[0],B[0])**2//S-2
    hi=max(A[1],B[1])**2//S+2
    assert above(p,lo,96)==above(q,lo,96)==1
    assert above(h,lo,96)>above(h,hi,96), ("increase precision",A,B)
    return 0

def run(n,orders):
    gs=[gap(comet(n,k)) for k in range((n-2)//2+1)]
    k=min(range(len(gs)),key=lambda i:gs[i][1]); G=gs[k]
    assert all(G[1]<g[0] for i,g in enumerate(gs) if i!=k)
    com={canon(comet(n,i)):i for i in range(len(gs))}
    stats=Counter(); groups={}; matches=[]; det=[]; closest_disagrees=0
    for h in orders:
        strong=[]
        for ia,(s,a) in enumerate(HEAD):
            A=handle(a,h-s); X=rb(A)
            if X[0]<=2*S and above(pd(A)[0],4,0)==0: continue
            assert X[1]-X[0]<=3
            strong.append((X[0],ia,A))
        strong.sort(); lower=[z[0] for z in strong]
        for iw,(s,w) in enumerate(HEAD):
            for b in range(2,6):
                if n-h-b-s<1: continue
                W=handle(w,n-h-b-s)
                for site in sites(W):
                    J=[tune(W,site,b,t) for t in range(b//2+1)]
                    Z=[rb(j) for j in J]
                    stats["screened_t"]+=len(J)
                    indices=set()
                    for L,U in Z:
                        # Conservative interval test, exhaustive over the strong list.
                        i=bisect_left(lower,L-2*G[1]-3)
                        j=bisect_right(lower,U+2*G[1])
                        indices.update(range(i,j))
                    for i in sorted(indices):
                        _,ia,A=strong[i]; X=rb(A)
                        if cmp(A,W)<=0: continue
                        ds=[(max(0,X[0]-U,L-X[1]),max(X[1]-L,U-X[0])) for L,U in Z]
                        if min(d[0] for d in ds)>2*G[1]: continue
                        stats["seeds"]+=1
                        signs=[cmp(A,j) for j in J]
                        # At x=r>2 the response decreases strictly with t.
                        assert signs==sorted(signs)
                        bracket={t for t,sg in enumerate(signs) if sg==0}
                        if not bracket:
                            m=next((t for t,x in enumerate(signs) if x>0),len(J))
                            bracket={t for t in (m-1,m) if 0<=t<len(J)}
                        tg={}
                        for t in sorted(range(len(J)),key=lambda t:(t not in bracket,t)):
                            key=(h,HEAD[ia],HEAD[iw],b,site,t)
                            j=J[t]; T=join(A,j); code=canon(T)
                            if code not in groups: groups[code]=(gap(T),key)
                            g=groups[code][0]; tg[t]=g; stats["full_t"]+=1
                            if not signs[t]:
                                stats["match"]+=1
                                if A!=j:
                                    stats["distinct_rooted_match"]+=1
                                    if h!=n-h or canon(A)!=canon(j):
                                        stats["distinct_unrooted_match"]+=1
                                        matches.append((g,key,gcdpoly(pd(A)[0],pd(j)[0]),X))
                            else: det.append((ds[t],key))
                        t=min(tg,key=lambda t:ds[t][1])
                        if all(ds[t][1]<ds[u][0] for u in tg if u!=t):
                            closest_disagrees+=any(v[1]<tg[t][0] for v in tg.values())
    non=sorted((g,key) for c,(g,key) in groups.items() if c not in com)
    losses=sum(g[0]>G[1] for g,key in non)
    print("ORDER",n,"strong orders",orders,"winner",k,"G*2^96",G,
          "counts",dict(stats),"distinct trees",len(groups),"noncomets",len(non),
          "certified noncomet losses",losses,"comet k represented",
          sorted(com[c] for c in groups if c in com),
          "nearest-detuning integer strictly suboptimal",closest_disagrees,flush=True)
    if non:
        g,key=non[0]
        print("best noncomet",key,"gap*2^96",g,"ratio interval *10^6",
              (g[0]*10**6//G[1],-(-g[1]*10**6//G[0])),flush=True)
    if matches: print("best genuinely unequal exact match (gap,key,gcd(y),r box):",min(matches),flush=True)
    if det:
        d,key=min(det)
        print("positive detuning: minimum enclosure *2^96",
              (min(z[0] for z,_ in det),min(z[1] for z,_ in det)),"witness",key,flush=True)
    print("elapsed",round(monotonic()-clock,1),flush=True)

for n,orders in [(35,[17,18]),(36,[17,18,19]),(39,[19,20]),(40,[19,20,21])]:
    if monotonic()-clock>205: break
    run(n,orders)
```
