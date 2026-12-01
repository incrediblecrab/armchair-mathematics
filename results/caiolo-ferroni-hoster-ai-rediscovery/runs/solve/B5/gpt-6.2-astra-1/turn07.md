```python
# Graphic matroids of generalized theta graphs: parallel paths with arbitrary
# lengths. Contracting a flat either keeps the terminals distinct (another
# theta graph) or identifies them (a bouquet of cycles). Enumerate both exactly.
from itertools import product
from functools import cache
from collections import Counter
from math import comb
from time import monotonic
import random, sympy as sp
x=sp.Symbol("x")
def theta(B):
    return (1,tuple(sorted(v for v in B if v>1))+((1,) if 1 in B else ()))
def bouquet(B):return (0,tuple(sorted(v for v in B if v>=2)))
def rank(M):return M[0]+sum(v-1 for v in M[1])
@cache
def terms(M):
    t,A=M
    # dynamic programming makes repeated paths inexpensive
    arr=Counter({():1})
    for a in A:
        nex=Counter()
        for B,m in arr.items():
            for j in range(a+1):
                nex[tuple(sorted(B+(j,)))]+=m*comb(a,j)
        arr=nex
    out=Counter()
    for B,m in arr.items():
        if t and 0 not in B:N=theta(B)
        elif 1 not in B:N=bouquet(B)
        else:continue
        if rank(N)!=rank(M):out[N]+=m
    return tuple(out.items())
@cache
def H(M):
    r=rank(M)
    if r==0:return (1,)
    p=[0]*r+[(-1)**r]
    for N,m in terms(M):
        d=r-rank(N);a=m*(-1)**(d+1)
        for j,c in enumerate(H(N)):
            for k in range(d+1):p[k+j]+=a*c
    assert p[-1]==0 and p[:-1]==p[-2::-1]
    return tuple(p[:-1])
def gamma(h):
    d=len(h)-1;a=list(h[:d//2+1])
    for i in range(len(a)):
        for j in range(i+1,len(a)):a[j]-=a[i]*comb(d-2*i,j-i)
    return a
def real(g):
    if len(g)<3:return True
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    p=sp.Poly.from_list(g[::-1],x)
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,e in p.sqf_list()[1])
def partitions(n,lo):
    if n==0:yield ()
    for i in range(lo,n+1):
        for a in partitions(n-i,i):yield (i,)+a
print('4-cycle',H(theta((2,2))),flush=True)
start=monotonic();tests=0;bad=None
for r in range(5,20):
    for A in partitions(r-1,1):
        if len(A)<2:continue
        for lead in [(),(1,)]:
            M=theta(lead+tuple(1+v for v in A))
            h=H(M);g=gamma(h);tests+=1
            if not real(g):bad=(M,h,g);break
        if bad or monotonic()-start>160:break
    if bad or monotonic()-start>160:break
print("Generalized theta cases",tests,"last rank",r,"failure",bad)
```
