```python
from pathlib import Path
src = r'''
from functools import lru_cache
from itertools import combinations, product
from math import comb
from fractions import Fraction
import sympy as sp

def subsets(L):
    L=tuple(L)
    return (s for k in range(len(L)+1) for s in combinations(L,k))
def flags(r,fn):
    return {s:fn(s) for s in subsets(range(1,r))}
def gamma(A):
    r=max(map(len,A))+1
    B=dict(A)
    for i in range(1,r):
        for s in B:
            if i in s: B[s]-=B[tuple(v for v in s if v!=i)]
    g=[0]*((r-1)//2+1)
    for s in subsets(range(1,r-1)):
        if all(j-i>=2 for i,j in zip(s,s[1:])):
            g[len(s)]+=B[tuple(v for v in range(1,r) if v not in s)]
    return g
def real(g):
    x=sp.Symbol("x")
    p=sp.Poly.from_list(g[::-1],x)
    return p.count_roots(-sp.oo,0)==p.sqf_part().degree()
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    if not 0<=k<=n:return 0
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def projective(q,N): # rank 7 family
    @lru_cache(None)
    def f(d,n,S):
        if not S:return 1
        s=S[-1]
        return sum(gauss(d,a,q)*comb(n,s-a)*f(a,s-a,S[:-1]) for a in range(max(0,s-n),min(d,s)+1))
    return flags(7,lambda S:f(6,N,S)+(q**6*comb(N,4)*(f(3,4,S[:-1])-f(3,4,S)) if 6 in S else 0))
def affine(q,m): # rank 4
    n=q**4;l=q**3*(q**3+q**2+q+1);p=q**2*(q**2+1)*(q**2+q+1)
    t=n*comb(m,2)+comb(m,3); b=m*q**2*(q**2+1); u=n*m+comb(m,2)
    return {():1,(1,):n+m,(2,):l+u,(3,):p+t,(1,2):q*l+2*u,(1,3):q**2*p+b+3*t,
       (2,3):(q*q+q)*p+q*q*b+3*t,(1,2,3):q*(q*q+q)*p+2*q*q*b+6*t}
@lru_cache(None)
def splits(S,d,e):
    if not S:return [((),())]
    s=S[-1]
    return [(I+(i,),J+(s-i,)) for I,J in splits(S[:-1],d,e)
            for i in range(max(0,s-e,I[-1] if I else 0),min(d,s,s-J[-1] if J else s)+1)]
def summed(A,B,r=None):
    d=max(map(len,A))+1;e=max(map(len,B))+1
    return flags(r or (d+e),lambda S:sum(A[tuple(sorted(set(I)-{0,d}))]*B[tuple(sorted(set(J)-{0,e}))] for I,J in splits(S,d,e)))
'''
Path('duals.py').write_text(src)
from duals import *
for q in (2,5,97):
 for N in (4,q**3):
    g=gamma(projective(q,N))
    print("C",q,N,real(g),[float(Fraction(i,g[0])) for i in g])
 A=affine(q,(q*q+1)//2)
 for r in (6,7,8):
    g=gamma(summed(A,A,r))
    print("A+A",q,r,real(g),[float(Fraction(i,g[0])) for i in g])
```
