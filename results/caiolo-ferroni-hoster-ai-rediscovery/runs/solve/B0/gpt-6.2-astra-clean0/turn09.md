```python
from math import comb,log,exp,prod
from functools import lru_cache as memo
from itertools import product
from collections import defaultdict
import random,time,numpy as np,sympy as sp
rng=random.Random(90474)
@memo(None)
def Q(n,k,q):
    if q==1:return comb(n,k)
    return prod(q**i-1 for i in range(n-k+1,n+1))//prod(q**i-1 for i in range(1,k+1))
def geom(d,q,aff=False):
    return [(i,(0 if i==0 else q**(i-1)) if aff else Q(i,1,q) if i else 0,
            {k:(1 if not k else q**(i-k)*Q(i-1,k-1,q)) if aff else Q(i,k,q) for k in range(i+1)}) for i in range(d+1)]
def trunc(P,r):
    ids=[i for i,(d,n,row) in enumerate(P) if d<r]+[len(P)-1]
    ix={v:i for i,v in enumerate(ids)}
    return [(min(r,P[i][0]),P[i][1],{ix[j]:v for j,v in P[i][2].items() if j in ix}) for i in ids]
def direct(P,Q):
    return [(d+k,n+m,{i*len(Q)+j:v*w for i,v in row.items() for j,w in col.items()}) for d,n,row in P for k,m,col in Q]
def rec(d,sub,top):
    if not d:return (1,)
    p=[0]*(d+2)
    for k,c,h in sub:
        u=c if k%2 else -c
        for j,b in enumerate(h):
            z=u*b;p[j]+=z;p[j+k+1]-=z
    for j in range(1,d+1):p[j]+=p[j-1]
    if not top:return tuple(p[:d+1])
    for k,c,h in sub:
        u=-c if k%2 else c
        for j,b in enumerate(h):p[j+k]+=u*b
    assert not p[d] and p[:d]==p[d-1::-1]
    return tuple(p[:d])
@memo(None)
def boo(i):return rec(i,[(i-j,comb(i,j),boo(j)) for j in range(i)],False)
def elong(P,k,r):
    span=[];F={}
    for i,(d,n,row) in enumerate(P):
        e=min(n,d+k)
        if i==len(P)-1:e=r
        elif e>=r:
            span.append([]);continue
        L=min(d+k-1,r-1,n)
        p=[comb(n,s) for s in range(L+1)]
        sub=[];small=[0]*e
        for j,v in row.items():
            if j==i:continue
            u,m,_=P[j];b=span[j]
            s1=min(u+k-1,L,len(b)-1)
            for s in range(s1+1):p[s]-=b[s]*v
            # To compute spanning subset counts, must subtract even large-nullity
            # subsets of smaller closure. Store all sizes up to r-1.
        p=[comb(n,s) for s in range(min(r-1,n)+1)]
        for j,v in row.items():
            if j==i:continue
            for s,c in enumerate(span[j]):p[s]-=c*v
        span.append(p)
        for j,v in row.items():
            u,m,_=P[j];b=span[j]
            for s in range(min(len(b),e,u+k)):small[s]+=v*b[s]
            if j!=i and m-u>=k and u+k<e:sub.append((e-u-k,v,F[j]))
        sub += [(e-s,c,boo(s)) for s,c in enumerate(small) if c]
        F[i]=rec(e,sub,i==len(P)-1)
    return F[len(P)-1]
# Include spanning-subset counts also for old flats above the new cutoff.
# They are unnecessary for small independent subsets of such large old rank?
# If old rank +k >=r, independent subsets of size <r can span them.
# Recompute span for every original flat in this case.
def elong(P,k,r):
    span=[];F={}
    for i,(d,n,row) in enumerate(P):
        e=min(n,d+k); top=i==len(P)-1
        if top:e=r
        p=[comb(n,s) for s in range(min(r-1,n)+1)]
        for j,v in row.items():
            if j!=i:
                for s,c in enumerate(span[j]):p[s]-=c*v
        span.append(p)
        if e>=r and not top:continue
        sub=[];small=[0]*e
        for j,v in row.items():
            u,m,_=P[j];b=span[j]
            for s in range(u,min(len(b),e,u+k)):small[s]+=v*b[s]
            if j!=i and m-u>=k and u+k<e:sub.append((e-u-k,v,F[j]))
        sub += [(e-s,c,boo(s)) for s,c in enumerate(small) if c]
        F[i]=rec(e,sub,top)
    return F[len(P)-1]
def gam(h):
    g=[];d=len(h)-1
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
near=1e20;best=None;tests=0;exact=0
def check(h,name):
    global near,best,tests,exact
    g=gam(h);d=len(g)-1;tests+=1
    if d<2:return
    if d==2:
        assert g[1]**2>=4*g[0]*g[2];exact+=1
    a=(log(g[0])-log(g[-1]))/d
    rr=np.roots([exp(log(v)+a*j-log(g[0])) for j,v in reversed(list(enumerate(g)))])
    if max(abs(rr.imag)/(1e-100+abs(rr.real)))>1e-5:
        t=sp.Symbol("t"); f=sp.Poly.from_list(g[::-1],t)
        if sum(m for _,m in f.intervals())<d:
            print("EXACT HIT",name,h,g,flush=True);raise SystemExit
    z=sorted(abs(rr));cl=min(v/u-1 for u,v in zip(z,z[1:]))
    if cl<near:near=cl;best=name
print('one elongation of U24:',elong(trunc(geom(4,1),2),1,3),flush=True)
start=time.monotonic()
while tests<7000 and time.monotonic()-start<222:
    args=[]
    for z in range(rng.choice([1,1,1,2])):
        d=rng.randint(2,12);t=rng.randint(1,d);q=rng.choice([1,2,3,11,101]);aff=rng.choice([True,False]) and q>1
        mult=rng.choice([1,1,1,2,5,50])
        p=trunc(geom(d,q,aff),t);p=[(a,b*mult,c) for a,b,c in p]
        args.append((d,q,aff,t,mult));P=direct(P,p) if z else p
    d,n,_=P[-1]
    if n<5 or n<=d:continue
    k=rng.randint(1,min(18,n-d));r=rng.randint(5,min(27,d+k)) if d+k>=5 else d+k
    check(elong(P,k,r),(args,k,r))
print('tested',tests,'exact quadratic checks',exact,'closest',near,best)
```
