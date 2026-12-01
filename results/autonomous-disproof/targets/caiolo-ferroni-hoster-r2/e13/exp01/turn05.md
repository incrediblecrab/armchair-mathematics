```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, gcd, inf, isfinite, sqrt
from collections import Counter
import time
import numpy as np
import sympy as sp
from sympy.polys.euclidtools import dup_discriminant

start = time.monotonic()

@cache
def G(q,i,j):
    if j==0 or j==i: return 1
    return G(q,i-1,j-1)+q**j*G(q,i-1,j)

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
            if e: add(A,step(prod(q,j,z),e,0),G(q,i,j)*comb(k,z))
    return tuple(A)

@cache
def low(q,a,k,b,cap,last):
    A=[0]*(1+(b-last)//2)
    for j in range(cap+1): add(A,step(prod(q,j,k),b-j-k,last),G(q,a,j))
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
    r=a+s+h
    T={}
    for p in range(a+s):
        for z in range(min(a+h,r-p)):
            cap=a if p<s and z<h else a-1-max(0,p-s)-max(0,z-h)
            A=list(low(q,a,p+z,r,cap,1))
            if z<h: add(A,step(single(q,a,s,z,p),h-z,1),1)
            if p<s: add(A,step(single(q,a,h,p,z),s-p,1),1)
            if any(A): T[p,z]=tuple(A)
    return T

@cache
def weights(N,B,ordinary):
    if not ordinary:
        return [[comb(N,p-i) for i in range(p+1)] for p in range(B+1)]
    # B! C(N+x,p), ordinary ascending coefficients.
    rows=[]; P=[1]
    for p in range(B+1):
        rows.append([c*(factorial(B)//factorial(p)) for c in P])
        P=[(N-p)*P[0]]+[P[i-1]+(N-p)*P[i] for i in range(1,len(P))]+[P[-1]]
    return rows

def transform(T,N,M,ordinary):
    n=len(next(iter(T.values())))
    U={}; V={}
    W=weights(N,max(i for i,j in T),ordinary)
    Z=weights(M,max(j for i,j in T),ordinary)
    for (p,j),g in T.items():
        for i,c in enumerate(W[p]):
            if c: add(U.setdefault((i,j),[0]*n),g,c)
    for (i,p),g in U.items():
        for j,c in enumerate(Z[p]):
            if c: add(V.setdefault((i,j),[0]*n),g,c)
    return {k:tuple(g) for k,g in V.items() if any(g)}

def wedge(T,swap):
    V={}; D=len(T[0,0])
    for (i,j),g in T.items():
        if swap: i,j=j,i
        for k in range(i+1): add(V.setdefault((k,i+j-k),[0]*D),g,comb(i,k))
    return {k:tuple(g) for k,g in V.items() if any(g)}

def signat(g,z):
    a,b=z.numerator,z.denominator
    v=g[-1]; h=1
    for c in reversed(g[:-1]):
        h*=b; v=c*h-v*a
    return v

@cache
def roots(g):
    if min(g)<0: return None
    d=len(g)-1
    while not g[-1]: g=g[:-1]
    rr=np.roots([c/max(g) for c in reversed(g)])
    if any(abs(z.imag)>1e-8*max(1e-80,abs(z.real)) or z.real>0 for z in rr): return None
    return sorted(-float(z.real) for z in rr)+[inf]*(d+1-len(g))

def separators(V):
    base=V[0,0]; d=len(base)-1
    if base[0]<=0 or base[-1]<=0: return None
    L=[0.]*(d-1); R=[inf]*(d-1)
    for g in V.values():
        u=roots(g)
        if u is None: return None
        for i in range(d-1):
            L[i]=max(L[i],u[i]); R[i]=min(R[i],u[i+1])
            if L[i]>R[i]*(1+1e-10): return None
    out=[]
    for j,(l,r) in enumerate(zip(L,R),1):
        if not isfinite(r) or l<=0: return None
        z=Fraction(sqrt(l*r)); sig=(-1)**j
        for v in (z.limit_denominator(100),z.limit_denominator(10000),z.limit_denominator(10**8),z):
            if v<=0 or (out and v<=out[-1]): continue
            if sig*signat(base,v)>0 and all(sig*signat(g,v)>=0 for g in V.values()):
                out.append(v); break
        else: return None
    return out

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

def interpolate(vals):
    # Return D! times the polynomial specified at consecutive 0,...,D.
    D=len(vals)-1; row=list(vals); c=[]
    while row:
        c.append(row[0]); row=[b-a for a,b in zip(row,row[1:])]
    P=[c[-1]]
    for j in reversed(range(D)):
        P=[c[j]*(factorial(D)//factorial(j))-j*P[0]]+[P[i-1]-j*P[i] for i in range(1,len(P))]+[P[-1]]
    while len(P)>1 and not P[-1]: P.pop()
    return P

def strip(T,n,h):
    d=len(next(iter(T.values())))-1
    B=max(j for i,j in T if i<=n)
    U=[[0]*(d+1) for _ in range(B+1)]
    for (i,j),g in T.items():
        if i<=n: add(U[j],g,comb(n,i))
    D=(2*d-2)*B
    gs=[]
    for y in range(D+2):
        A=[0]*(d+1)
        for j,g in enumerate(U): add(A,g,comb(h+1+y,j))
        gs.append(tuple(A))
    ds=[int(dup_discriminant(list(reversed(g)),sp.ZZ)) for g in gs]
    diag=[]
    for vals,k in (([g[0] for g in gs],B),([g[-1] for g in gs],B),(ds,D)):
        P=interpolate(vals[:k+1])
        assert sum(c*(k+1)**i for i,c in enumerate(P))==factorial(k)*vals[k+1]
        diag.append((len(P)-1,sum(c<0 for c in P),sum(c==0 for c in P),P[0]>0))
    return diag,sturm(gs[0]),gs[4]

T=table(9,15,1,1)
for u in (3,5,6,7):
    diag,S,g=strip(T,1+u,1)
    print("strip q=9 (15,1,1) u=",u,"(degree,#negative,#zero,positive constant) for endpoints,disc",diag,
          "endpoint sqf/Sturm",S,flush=True)
    if u==3: print("Gamma at (3,5)",g,flush=True)

for q in (3,5,7,9):
    bad=[]; tail=[]; stats=Counter()
    for r in range(9,18):
        for a in range(1,r-1):
            for s in range(1,(r-a)//2+1):
                h=r-a-s
                T=table(q,a,s,h)
                if separators(transform(T,s+1,h+1,False)) is not None: continue
                bad.append((a,s,h))
                V=transform(T,s+8,h+8,True)
                if separators(V) is not None:
                    stats["full real quadrant"]+=1; continue
                flags=[separators(wedge(V,b)) is not None for b in (False,True)]
                stats["wedges passed"]+=sum(flags)
                if not all(flags): tail.append((a,s,h,int(not flags[0])+2*int(not flags[1])))
    print("q",q,"initial misses",len(bad),bad,"tail stats",dict(stats),
          "remaining wedge masks",tail,"sec",round(time.monotonic()-start,1),flush=True)
    for f in (prod,step,single,low,roots): f.cache_clear()
```
