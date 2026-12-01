```python
from pathlib import Path
src = r'''
from functools import lru_cache as cache
from math import comb
from collections import Counter
import numpy as np
from random import choice, randrange, sample, seed
seed(123)
O=()
def B(n):return ('b',n) if n else O
def P(n,q):return ('p',n,q) if n>=2 else B(n)
@cache(None)
def rank(M):
    if not M:return 0
    if M[0] in ('b','p','t','k'):return M[1]
    if M[0]=='s':return sum(map(rank,M[1:]))
    if M[0]=='c':return 1+rank(M[2])
def S(*args):
    a=[m for x in args for m in (x[1:] if x and x[0]=='s' else (x,)) if m]
    n=sum(rank(x) for x in a if x[0]=='b')
    a=[x for x in a if x[0]!='b']+([B(n)] if n else [])
    return ('s',*sorted(a)) if len(a)>1 else (a[0] if a else O)
def T(r,M):
    if r>=rank(M):return M
    if r<=1:return B(r)
    if M[0]=='t':M=M[2]
    return ('t',r,M)
def C(q,M):
    if not M:return B(1)
    if M[0]=='p' and M[2]==q or M==B(1):return P(rank(M)+1,q)
    return ('c',q,M)
def K(r):return ('k',r) if r>=2 else B(r)
@cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@cache(None)
def sub(M):
    r=rank(M)
    if not M:return {O:1}
    m=M[0]
    if m=='b':return {B(k):comb(r,k) for k in range(r+1)}
    if m=='p':return {P(k,M[2]):gb(r,k,M[2]) for k in range(r+1)}
    if m=='t':return {**{x:k for x,k in sub(M[2]).items() if rank(x)<r},M:1}
    if m=='s':
        d={O:1}
        for z in M[1:]:
            b=Counter()
            for u,nu in d.items():
                for v,nv in sub(z).items():b[S(u,v)]+=nu*nv
            d=b
        return d
    if m=='c':
        q,N=M[1:]; b=Counter()
        for u,n in sub(N).items():
            b[u]+=n*q**rank(u)
            b[C(q,u)]+=n
        return b
    if m=='k':
        d=Counter()
        for k in range(1,r+2):
            for u,n in (sub(K(r-k)) if k<=r else {O:1}).items():
                d[S(K(k-1),u)]+=n*comb(r,k-1)
        return d
@cache(None)
def FH(M):
    r=rank(M)
    if not r:return ((1,),(1,))
    f=[0]*(r+1);h=[0]*r
    for z,n in sub(M).items():
        d=r-rank(z)
        if not d:continue
        n=n if d%2 else -n
        for i,a in enumerate(FH(z)[0]):
            v=n*a
            for j in range(i,i+d):h[j]+=v
            for j in range(i,i+d+1):f[j]+=v
    return tuple(f),tuple(h)
def gamma(p):
    p=list(p);d=len(p)-1;g=[]
    for i in range(d//2+1):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    assert not any(p)
    return g
def check(M):
    g=gamma(FH(M)[1])
    if len(g)<3 or not g[-1]:return 1
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/(g[1]**2)
    rat=(g[0]/g[-1])**(1/(len(g)-1))
    roots=np.roots([float(v/g[0])*rat**i for i,v in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots)>1.e-6:return -1
    a=sorted(-x.real for x in roots)
    return min((v-u)/v for u,v in zip(a,a[1:]))
'''
Path('dualsearch.py').write_text(src)
from dualsearch import *
for M in [K(5),P(6,2),T(3,B(4)),C(4,S(B(2),P(3,2)))]:
 print(M,FH(M)[1],gamma(FH(M)[1]),check(M))
```

