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

# A single catalogue of tuned limbs can certify several orders. The cut is
# deliberately allowed to reverse the two original heads and to be off-center.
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
def hand(a,d):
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
def comet(n,k): return join(((),)*k,hand(((),)*k,n-2*k-2))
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
@lru_cache(maxsize=72000)
def pd(a):
    p=d=(1,)
    for c in a:
        q,e=pd(c); p,d=edge(mul(p,q),mul(d,e)),mul(d,q)
    return p,d
B=96; S=1<<B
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
    for _ in range(14):
        f=val(c,x); df=val(e,x)
        if not df: break
        dx=f//df; x-=dx
        if abs(dx)<=1: break
    lo,hi=x-2,x+2
    fine=(lo>0 and k==1 and above(p,(lo>>90)-1,6)==1
          and val(c,lo)<0 and val(c,hi)>0)
    if fine and k==1:
        return isqrt(lo*S),isqrt(hi*S)+1
    if not (lo>=0 and above(p,lo,B)>=k and above(p,hi,B)<k):
        lo,hi=0,(2+sum(map(abs,p)))*S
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
def ev(pair,x):
    p,d=pair; y=x*x; m=max(len(p),len(d))
    return (val(co(p,0,2*B),y)*y**(m-len(p)),
            val(co(d,0,2*B),y)*y**(m-len(d)))
def loopcap(a,H):
    # Floating guess, then a certified upper bound for the looped radius.
    x=max(H+1,int((eig(a,True)[-1]+1.e-13)*S))
    p,d=ev(pd(a),x)
    if x*p>S*d: return x
    x=H+S+1
    return x
def leafok(pair,H,U):
    x=H+U+1; p,d=ev(pair,x)
    assert p>0
    return x*x*p>=S*S*d
def secondok(pair,x,p,d):
    return p<0 and x*p<S*d and above(pair[0],x*x,2*B)==1

def batch(m,ns):
    data=[]
    for n in ns:
        h=n-m
        assert h>=10 and m-10-5>=1 and h+1<=(n-5)//2
        gs=[gap(comet(n,k)) for k in range((n-2)//2+1)]
        k=min(range(len(gs)),key=lambda i:gs[i][1]); G=gs[k]
        assert all(G[1]<g[0] for i,g in enumerate(gs) if i!=k)
        cs={canon(comet(n,i)):i for i in range(len(gs))}
        incumbents=[]
        for j in range(2,8):
            a=((),)*j+(((),),); T=join(a,hand(a,n-2*j-6))
            incumbents.append((gap(T),canon(T)))
        # Also test the two-edge arm at either middle path vertex of a comet.
        for j in (7,8,9):
            ell=n-2-2*j
            if ell<4: continue
            star=((),)*j
            for d in {(ell-1)//2,ell//2}:
                a=hand(star,d-1); v=tuple(sorted((a,((),))))
                T=join(star,hand(v,ell-2-d))
                incumbents.append((gap(T),canon(T)))
        (il,U),known=min(incumbents)
        assert known not in cs
        arr=[]
        for s,a in heads:
            A=hand(a,h-s); pair=pd(A); l,u=rb(A)
            # Every J contains this path starting at its tip.
            ext,_=rb(hand(A,m-5-10+1))
            assert ext>u+U,("longer strong-high test needed",n,s,a)
            cap=loopcap(A,u)
            arr.append((ext,A,pair,cap,u))
        arr.sort()
        data.append((n,k,G,U,known,cs,arr,[e[0] for e in arr],{},Counter()))
    maxU=max(z[3] for z in data)
    seen=set()
    for s,w in heads:
        for b in range(2,6):
            W=hand(w,m-b-s)
            for path in sites(W):
                for t in range(b//2+1):
                    J=tune(W,path,b,t)
                    if J in seen: continue
                    seen.add(J)
                    jp=pd(J); jl,ju=rb(J)
                    if not leafok(jp,ju,maxU): continue
                    for n,k,G,U,known,cs,arr,low,exact,st in data:
                        if U!=maxU and not leafok(jp,ju,U): continue
                        st["viable"]+=1
                        # In any survivor rho(J)>rho(A), since R>=ext>rho(A)+U
                        # and lambda_2<=max(rho(A),rho(J)).
                        hi=ju+U+1; lo=jl-U-1
                        end=bisect_right(low,hi)
                        if not end: continue
                        q,e=ev(jp,lo); reg=secondok(jp,lo,q,e)
                        Q,E=ev(jp,hi); assert Q>0
                        for ext,A,ap,cap,au in arr[:end]:
                            if reg and cap<lo: continue
                            st["joined"]+=1
                            P,D=ev(ap,hi)
                            assert P>0 and hi>au
                            if hi*hi*P*Q<S*S*D*E: continue
                            p,d=ev(ap,lo); det=lo*lo*p*q-S*S*d*e
                            if p*q*det:
                                ka=0 if lo>au else above(ap[0],lo*lo,2*B)
                                kj=0 if lo>ju else above(jp[0],lo*lo,2*B)
                                change=0 if (det>0)==(p*q>0) else (1 if d*p>0 else -1)
                                count=ka+kj+change
                            else:
                                P=edge(mul(ap[0],jp[0]),mul(ap[1],jp[1]))
                                count=above(P,lo*lo,2*B)
                            if count<2: continue
                            T=join(A,J); c=canon(T)
                            if c not in exact: exact[c]=gap(T)
    for n,k,G,U,known,cs,arr,low,exact,st in data:
        assert known in exact
        non=sorted((g,c) for c,g in exact.items() if c not in cs)
        best,winner=non[0]
        assert all(best[1]<g[0] or best==g for g,c in non) and best[0]>G[1]
        print("n,m,k",n,m,k,"rooted pairs",719*len(seen),"joined rank tests",st["joined"],
              "isolated distinct",len(exact),"G*2^96",G,"least noncomet*2^96",best,
              "ratio*10^6",(best[0]*10**6//G[1],-(-best[1]*10**6//G[0])),
              "incumbent attains",winner==known,flush=True)
    print("batch seconds cumulative",round(monotonic()-start,1),flush=True)

start=monotonic()
batch(25,[37,38,41,42,43])
batch(29,[44,45,46,47,49,50,51])
if monotonic()-start<124:
    batch(34,[52,53,54,55,56,57,58,59])
```
