```python
from pathlib import Path
import sys, time
from ctypes.util import find_library
from shutil import which

src = r'''
from functools import cache
from math import comb, factorial
from collections import Counter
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
    cut={3:(99,99,99,10,10,11,11,11,11),5:(99,8,9,9,9,10,10,10,10),
         7:(99,8,9,9,9,9,10,10,10),9:(99,8,8,9,9,9,9,10,10)}[q]
    return [(a,s,r-a-s) for r in range(9,18) for a in range(cut[r-9],r-1)
            for s in range(1,(r-a)//2+1)
            if not(q==3 and r==17 and a==11 and s<3)]

def at(T,n,m):
    v=[0]*len(next(iter(T.values())))
    for (i,j),g in T.items(): add(v,g,comb(n,i)*comb(m,j))
    return v

def disc(g):
    assert g[-1]>0
    return int(dup_discriminant(g[::-1],sp.ZZ))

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

def dif(v):
    row=list(v); c=[]
    while row:
        c.append(row[0]); row=[b-a for a,b in zip(row,row[1:])]
    return c

@cache
def scales(n):
    f=factorial(n)
    return [f//factorial(i) for i in range(n+1)]

def ordinary(c,n):
    # n! times the polynomial sum c_i C(X,i), even for len(c)<n+1.
    fac=scales(n)
    p=[c[-1]*fac[len(c)-1]]
    for j in reversed(range(len(c)-1)):
        p=[c[j]*fac[j]-j*p[0]]+[p[i-1]-j*p[i] for i in range(1,len(p))]+[p[-1]]
    return p

def eval2(P,x,y):
    v=0
    for row in reversed(P):
        c=0
        for b in reversed(row): c=c*y+b
        v=v*x+c
    return v

def grid(T,N,M,A,B,D,fn):
    d=len(next(iter(T.values()))); nx=max(i for i,j in T); ny=max(j for i,j in T)
    # First shift only the first binomial coordinate, then specialize the second.
    U={}
    for (p,j),g in T.items():
        for i in range(max(0,p-N),p+1):
            add(U.setdefault((i,j),[0]*d),g,comb(N,p-i))
    X=[[] for _ in range(A+1)]
    for y in range(B+1):
        df=[[0]*d for _ in range(nx+1)]
        cy=[comb(M+y,j) for j in range(ny+1)]
        for (i,j),g in U.items(): add(df[i],g,cy[j])
        vals=[]
        for x in range(min(A,D-y)+1):
            vals.append(fn(df[0]))
            for k in range(nx):
                df[k]=[a+b for a,b in zip(df[k],df[k+1])]
        for i,c in enumerate(dif(vals)): X[i].append(c)
    # Convert differences in x into ordinary y-polynomials, then convert x.
    Y=[ordinary(dif(v),B) for v in X]
    P=[[] for _ in range(A+1)]
    for j in range(B+1):
        col=[Y[i][j] for i in range(min(A,D-j)+1)]
        for i,c in enumerate(ordinary(col,A)): P[i].append(c)
    scale=factorial(A)*factorial(B)
    for x,y in ((A+3,2),(4,B+1)):
        assert eval2(P,x,y)==scale*fn(at(T,N+x,M+y))
    return P

def stats(P):
    neg=sum(c<0 for row in P for c in row)
    nnz=sum(c!=0 for row in P for c in row)
    deg=max(i+j for i,row in enumerate(P) for j,c in enumerate(row) if c)
    return (deg,nnz,neg,P[0][0]>0)

def wedge(P,swap):
    D=max(i+len(row)-1 for i,row in enumerate(P))
    V=[[0]*(D+1-i) for i in range(D+1)]
    for i,row in enumerate(P):
        for j,c in enumerate(row):
            if not c: continue
            p=j if swap else i
            for k in range(p+1): V[k][i+j-k]+=comb(p,k)*c
    return V

def case(q,a,s,h):
    T=table(q,a,s,h); N=s+8; M=h+8
    I=max(i for i,j in T); J=max(j for i,j in T); K=max(i+j for i,j in T)
    base=at(T,N,M); d=len(base)-1
    S=sturm(base)
    assert S==(d,(d,0,0))
    out=[]
    for mult,fn in ((1,lambda g:g[0]),(1,lambda g:g[-1]),(2*d-2,disc)):
        P=grid(T,N,M,mult*I,mult*J,mult*K,fn)
        info=stats(P)
        if info[2]:
            left,right=stats(wedge(P,False)),stats(wedge(P,True))
        else:
            left=right=None  # The original quadrant certificate already implies both wedge signs.
        out.append((info,left,right))
    return S,out
'''
import tempfile
with tempfile.TemporaryDirectory(prefix="chow_grid_", dir=".") as ws:
    p=Path(ws).resolve()
    (p/"grid7.py").write_text(src)
    sys.path.insert(0,str(p))
    from grid7 import case, misses
    print("available exact acceleration", {n:find_library(n) for n in ("gmp","gmpxx","flint","pari")},
          {n:which(n) for n in ("gcc","g++","gp","Singular")}, flush=True)
    jobs=[(9,8,1,1),(3,11,1,1),(9,15,1,1),(5,11,2,4),(7,10,3,3)]
    jobs += [(3,*k) for k in misses(3) if (3,*k) not in jobs]
    clock=time.monotonic()
    for k in jobs:
        t=time.monotonic()
        S,R=case(*k)
        print("q,a,s,h",k,"anchor",S,"(degree,nonzero,negative,positive constant): original and failed-sign wedges",R,
              "sec",round(time.monotonic()-t,2),flush=True)
        if time.monotonic()-clock>218: break
```
