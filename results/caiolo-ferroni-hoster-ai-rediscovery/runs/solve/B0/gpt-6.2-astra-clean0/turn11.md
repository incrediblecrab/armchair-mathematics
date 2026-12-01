```python
from math import comb,prod,log,exp
from functools import lru_cache as memo
from itertools import product
from time import monotonic
import random,numpy as np,sympy as sp
rng=random.Random(2573558)
@memo(None)
def Q(n,k,q):
    if q==1:return comb(n,k)
    return prod(q**j-1 for j in range(n-k+1,n+1))//prod(q**j-1 for j in range(1,k+1))
@memo(None)
def St(n,k):
    if n==0 or k==0 or k>n:return int(n==k)
    return St(n-1,k-1)+k*St(n-1,k)
def geom(r,q):
    return [(d,{j:Q(d,j,q) for j in range(d+1)}) for d in range(r+1)]
def graph(r):
    return [(d,{j:St(d+1,j+1) for j in range(d+1)}) for d in range(r+1)]
def uniform(r,n):
    return [(d,{j:comb(n-r+d,d-j) for j in range(1,d+1)}|{0:1}) for d in range(r+1)]
def direct(A,B):
    return [(d+e,{k*len(B)+l:v*w for k,v in row.items() for l,w in col.items()})
            for d,row in A for e,col in B]
def cone(A,B,c,q):
    # Upper interval types: a flat with nonzero projection forces its
    # contraction to contain the entire residual common subspace.
    rc=A[-1][0]; rb=B[-1][0];assert rc<=c and rb
    P=[]
    for i,(r,row) in enumerate(B[:-1]):
        for k in range(c+1):
            z={}
            for j,v in row.items():
                u=r-B[j][0]
                for h in range(k+1):
                    z[j*(c+1)+h]=v*Q(k,h,q)*q**(h*u)
            P.append((k+r,z))
    ix=len(P)
    for i,(s,row) in enumerate(A):
        k=c-rc+s
        z={ix+j:v for j,v in row.items()}
        for j,v in B[-1][1].items():
            if j==len(B)-1:continue
            u=rb-B[j][0]
            for h in range(k+1):
                z[j*(c+1)+h]=v*Q(k,h,q)*q**(h*u)
        P.append((k+rb,z))
    return P
def calc(P):
    hs=[]
    for i,(r,row) in enumerate(P):
        if not r:hs.append((1,));continue
        p=[0]*(r+2)
        for j,v in row.items():
            if i==j:continue
            d=r-P[j][0];u=v if d%2 else -v
            for k,b in enumerate(hs[j]):
                z=u*b;p[k]+=z;p[k+d+1]-=z
        for j in range(1,r+1):p[j]+=p[j-1]
        assert p[r]+(-1)**r==0 and p[:r]==p[r-1::-1]
        hs.append(tuple(p[:r]))
    return hs[-1]
def gam(h):
    g=[];d=len(h)-1
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def check(P,name):
    global near,tests
    h=calc(P);g=gam(h);d=len(g)-1;tests+=1
    if d<2:return
    l=(log(g[0])-log(g[-1]))/d
    co=[exp(log(v)+i*l-log(g[0])) for i,v in reversed(list(enumerate(g)))]
    rt=np.roots(co);z=sorted(abs(rt))
    cl=min(v/u-1 for u,v in zip(z,z[1:]))
    if max(abs(rt.imag)/(1e-100+abs(rt.real)))>1e-6:
        t=sp.Symbol("t"); f=sp.Poly.from_list(g[::-1],t)
        if sum(m for _,m in f.intervals())<d:
            print("EXACT HIT",name,h,g,flush=True);raise SystemExit
    if cl<near[0]:near=(cl,name)
print('PG rank 4 from two binary factors',calc(cone(geom(2,2),geom(2,2),2,2)),calc(geom(4,2)),flush=True)
def pick(r,q):
    typ=rng.randrange(5)
    if typ==0:return graph(r),('K',r)
    if typ==1:return geom(r,1),('bool',r)
    if typ==2:
        n=rng.randint(r,max(r,min(3*r+1,q+1)))
        return uniform(r,n),('U',r,n)
    if typ==3 and r>1:
        a=rng.randint(1,r-1);return direct(graph(a),geom(r-a,1)),('K+bool',a,r-a)
    return geom(r,q),('PG',r,q)
start=monotonic();near=(1e8,None);tests=0
while tests<10000 and monotonic()-start<225:
    q=rng.choice([2,3,11,101,1009,65537])
    a=rng.randint(0,7);b=rng.randint(1,8)
    A,na=pick(a,q);B,nb=pick(b,q)
    c=a+rng.choice([0,0,1,2,4])
    P=cone(A,B,c,q);name=(na,nb,c,q)
    if rng.random()<0.45:
        d=rng.randint(1,5);D,nd=pick(d,q)
        if rng.randrange(2):P=cone(P,D,c+b+rng.randint(0,2),q);name=('recone-A',name,nd,P[-1][0])
        else:P=cone(D,P,d+rng.randint(0,2),q);name=('recone-B',nd,name,P[-1][0])
    check(P,name)
print('cone samples',tests,'closest gamma root relative gap',near)
```
