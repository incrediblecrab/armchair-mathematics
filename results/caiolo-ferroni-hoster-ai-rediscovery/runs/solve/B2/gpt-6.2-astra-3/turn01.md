```python
from pathlib import Path
src = r'''
import math,itertools
from functools import lru_cache as cache
from math import comb
import sympy as sp
x=sp.symbols('x')
def subsets(S):
    for k in range(len(S)+1):
        yield from itertools.combinations(S,k)
def gamma(r,alpha,aug=False):
    a=tuple(range(1,r))
    g=[0]*((r-(not aug))//2+1)
    for S in subsets(a if aug else a[:-1]):
        if any(b==c+1 for c,b in zip(S,S[1:])):continue
        C=tuple(i for i in a if i not in S)
        g[len(S)]+=sum((-1)**(len(C)-len(T))*alpha(T) for T in subsets(C))
    return g
def rr(g):
    p=sp.Poly.from_list(g[::-1],x)
    return sum(f.count_roots(-sp.oo,0)*e for f,e in p.sqf_list()[1])==p.degree()
@cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@cache(None)
def pf(q,d,n,S):
    if not S:return 1
    s=S[-1]
    return sum(ga(d,a,q)*comb(n,s-a)*pf(q,a,s-a,S[:-1]) for a in range(max(0,s-n),min(d,s)+1))
def cf(q,n):
    def f(S):
        z=pf(q,6,n,S)
        if S and S[-1]==6:z+=q**6*comb(n,4)*(pf(q,3,4,S[:-1])-pf(q,3,4,S))
        return z
    return f
def af(q,m):
    a=q**4;b=q**3*(q**3+q*q+q+1);c=q*q*(q*q+1)*(q*q+q+1)
    d=a*comb(m,2)+comb(m,3);u=m*q*q*(q*q+1)
    return {():1,(1,):a+m,(2,):b+a*m+comb(m,2),(3,):c+d,
    (1,2):q*b+2*(a*m+comb(m,2)),(1,3):q*q*c+u+3*d,
    (2,3):(q*q+q)*c+q*q*u+3*d,(1,2,3):q*(q*q+q)*c+2*q*q*u+6*d}.__getitem__
def product(factors,S):
    if not S:return 1
    rks=[r for r,f in factors]
    @cache(None)
    def rec(i,left):
        if i==len(rks):return int(not any(left))
        r,f=factors[i]
        val=0
        for R in itertools.combinations_with_replacement(range(r+1),len(S)):
            new=tuple(s-v for s,v in zip(left,R))
            if min(new)<0 or any(b<a for a,b in zip(new,new[1:])) or max(new)>sum(rks[i+1:]):continue
            val+=f(tuple(sorted(set(R)-{0,r})))*rec(i+1,new)
        return val
    return rec(0,S)
'''
Path('duals.py').write_text(src)
from duals import *
for q in (2,5,97,512,10009):
    for aug in (False,True):
        g=gamma(7,cf(q,q**3),aug)
        print('projective',q,aug,rr(g),[round(i/g[0],7) for i in g])
for q in (3,17,97,1009):
    f=af(q,(q*q+1)//2)
    h=cache(None)(lambda S:product([(4,f)]*2,S))
    for r in (6,7,8):
        g=gamma(r,h)
        print('affine square',q,r,rr(g),[round(i/g[0],7) for i in g])
```
