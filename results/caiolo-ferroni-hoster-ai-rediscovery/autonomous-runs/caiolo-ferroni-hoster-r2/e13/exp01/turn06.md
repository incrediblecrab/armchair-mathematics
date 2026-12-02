```python
from functools import cache
from math import comb, factorial
from collections import Counter
import time
import sympy as sp
from sympy.polys.euclidtools import dup_discriminant

@cache
def ga(q,i,j):
    if j in (0,i): return 1
    return ga(q,i-1,j-1)+q**j*ga(q,i-1,j)

def add(A,B,c):
    for j,b in enumerate(B): A[j]+=c*b

@cache
def step(P,e,last):
    b=e-last
    A=[0]*(len(P)+b//2)
    for k in range(b//2+1):
        m=(-1)**(e+1+k)*comb(b-k,k)
        for j,c in enumerate(P): A[k+j]+=m*c
    return tuple(A)

@cache
def prod(q,i,k):
    if not i+k: return (1,)
    A=[0]*(1+(i+k)//2)
    for j in range(i+1):
        for z in range(k+1):
            e=i+k-j-z
            if e: add(A,step(prod(q,j,z),e,0),ga(q,i,j)*comb(k,z))
    return tuple(A)

@cache
def low(q,a,k,b,cap,last):
    A=[0]*(1+(b-last)//2)
    for j in range(cap+1): add(A,step(prod(q,j,k),b-j-k,last),ga(q,a,j))
    return tuple(A)

@cache
def single(q,a,s,l,p):
    b=a+s+l
    A=[0]*(1+b//2)
    cap=a if p<s else a-1-(p-s)
    for z in range(l+1):
        add(A,low(q,a,p+z,b,cap,0),comb(l,z))
        if z<l: add(A,step(single(q,a,s,z,p),l-z,0),comb(l,z))
    return tuple(A)

def table(q,a,s,h):
    r=a+s+h; T={}
    for p in range(a+s):
        for z in range(min(a+h,r-p)):
            cap=a if p<s and z<h else a-1-max(0,p-s)-max(0,z-h)
            A=list(low(q,a,p+z,r,cap,1))
            if z<h: add(A,step(single(q,a,s,z,p),h-z,1),1)
            if p<s: add(A,step(single(q,a,h,p,z),s-p,1),1)
            if any(A): T[p,z]=tuple(A)
    return T

def misses(q):
    # The 147 failures printed in turn 5, compressed by rank.
    cut={3:(99,99,99,10,10,11,11,11,11),5:(99,8,9,9,9,10,10,10,10),
         7:(99,8,9,9,9,9,10,10,10),9:(99,8,8,9,9,9,9,10,10)}[q]
    return [(a,s,r-a-s) for r in range(9,18) for a in range(cut[r-9],r-1)
            for s in range(1,(r-a)//2+1)
            if not(q==3 and r==17 and a==11 and s<3)]

@cache
def factrat(D):
    return [factorial(D)//factorial(i) for i in range(D+1)]

def interpolate(vals):
    D=len(vals)-1
    row=list(vals); c=[]; fac=factrat(D)
    while row:
        c.append(row[0]); row=[b-a for a,b in zip(row,row[1:])]
    P=[c[-1]]
    for j in reversed(range(D)):
        P=[c[j]*fac[j]-j*P[0]]+[P[i-1]-j*P[i] for i in range(1,len(P))]+[P[-1]]
    while len(P)>1 and not P[-1]: P.pop()
    return P

def horner(P,y):
    v=0
    for c in reversed(P): v=v*y+c
    return v

def sturm(g):
    f=sp.Poly.from_list(list(reversed(g)),sp.Symbol('t'),domain=sp.ZZ).sqf_part()
    seq=[f,f.diff()]
    while seq[-1].degree()>0:
        b=seq[-1]
        rem=-seq[-2].prem(b if b.LC()>0 else -b)
        seq.append(rem.primitive()[1])
    def changes(v):
        v=[bool(x>0) for x in v if x]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return int(f.degree()),tuple(changes(v) for v in (
        [p.LC()*(-1)**p.degree() for p in seq],[p.TC() for p in seq],[p.LC() for p in seq]))

def strip(T,n,h):
    d=len(next(iter(T.values())))-1
    B=max(j for i,j in T if i<=n)
    U=[[0]*(d+1) for _ in range(B+1)]
    for (i,j),g in T.items():
        if i<=n: add(U[j],g,comb(n,i))
    D=(2*d-2)*B
    # In binomial basis, advancing one integer argument costs additions.
    diff=[[0]*(d+1) for _ in U]
    for j,g in enumerate(U):
        for k in range(max(0,j-h-1),j+1): add(diff[k],g,comb(h+1,j-k))
    gs=[]
    for y in range(D+2):
        gs.append(tuple(diff[0]))
        for k in range(B):
            diff[k]=[x+y for x,y in zip(diff[k],diff[k+1])]
    assert all(g[-1]>0 for g in gs)
    ds=[int(dup_discriminant(list(reversed(g)),sp.ZZ)) for g in gs]
    degrees=[]; nz=0; neg=0
    for vals,k in (([g[0] for g in gs],B),([g[-1] for g in gs],B),(ds,D)):
        P=interpolate(vals[:k+1])
        assert horner(P,k+1)==factorial(k)*vals[k+1]
        degrees.append(len(P)-1)
        neg+=sum(c<0 for c in P)
        nz+=sum(c==0 for c in P)
        if P[0]<=0: neg+=1
    S=sturm(gs[0])
    return tuple(degrees),neg,nz,S

clock=time.monotonic()
for q,total in [(3,22),(5,39),(7,41),(9,45)]:
    triples=misses(q)
    assert len(triples)==total,(q,len(triples))
    counts=Counter(); ds=Counter(); unresolved=[]
    for a,s,h in triples:
        T=table(q,a,s,h)
        for swapped in range(1+(s!=h)):
            S,H=(h,s) if swapped else (s,h)
            V={(j,i):g for (i,j),g in T.items()} if swapped else T
            for u in (3,5,6,7):
                deg,neg,zero,(sq,var)=strip(V,S+u,H)
                d=(a+s+h-1)//2
                counts["slices"]+=1; ds[d]+=1
                counts["strictly positive coefficients throughout"]+=int(neg==zero==0)
                counts["coefficients equal to zero"]+=zero
                counts["endpoint full negative count"]+=int((sq,var)==(d,(d,0,0)))
                if neg or (sq,var)!=(d,(d,0,0)): unresolved.append((a,S,H,u,neg,sq,var))
    print("q",q,"triples",len(triples),dict(counts),"by Gamma degree",dict(sorted(ds.items())),
          "unresolved",unresolved,"elapsed",round(time.monotonic()-clock,1),flush=True)
    for f in (prod,step,single,low): f.cache_clear()
```
