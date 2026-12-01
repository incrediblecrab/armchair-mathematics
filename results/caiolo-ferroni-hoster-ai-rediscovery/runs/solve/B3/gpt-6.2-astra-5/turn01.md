```python
from pathlib import Path
src = r'''
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial
from fractions import Fraction
import numpy as np
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
def rank(M):return M[1]
def P(r,q):return ('p',r,q)
def A(r,q):return ('a',r,q)
def U(r,n):return ('u',r,n)
def trunc(M,r):return ('t',r,M) if r<rank(M) else M
def plus(M,N,r=None):
    if r is not None:
        M,N=trunc(M,min(r,rank(M))),trunc(N,min(r,rank(N)))
    S=('s',rank(M)+rank(N),M,N)
    return trunc(S,r) if r is not None else S
@lru_cache(None)
def chains(M,S):
    # Number of chains at a strictly increasing tuple of internal ranks.
    if not S:return 1
    a,r,*par=M
    if a=='t':return chains(par[0],S)
    if a in ('p','a','u','b'):
        n=par[0]; tot=1; last=r
        for k in reversed(S):
            if a=='p':c=gauss(last,k,n)
            elif a=='a':c=n**(last-k)*gauss(last-1,k-1,n)
            elif a=='u':c=comb(n if last==r else last,k)
            elif a=='b':
                # partition lattice, count upward instead (see below)
                from sympy.functions.combinatorial.numbers import stirling
                break
            tot*=c;last=k
        if a=='b':
            last=r+1
            for k in S:
                cur=r+1-k
                tot*=int(stirling(last,cur,kind=2));last=cur
        return tot
    if a=='s':
        X,Y=par; rx,ry=rank(X),rank(Y)
        def rec(j,x,y,sx,sy):
            if j==len(S): return chains(X,sx)*chains(Y,sy)
            h=S[j]
            return sum(rec(j+1,i,h-i,sx+((i,) if x<i<rx else ()),sy+((h-i,) if y<h-i<ry else ())) for i in range(max(x,h-ry),min(rx,h-y)+1))
        return rec(0,0,0,(),())
    raise ValueError(a)
@lru_cache(None)
def weights(r):
    W=[[0]*(1<<(r-1)) for _ in range((r-1)//2+1)]
    for s in range(1<<max(0,r-2)):
        if s&(s>>1): continue
        c=(1<<(r-1))-1-s;t=c
        while True:
            W[s.bit_count()][t]+=(-1)**((c^t).bit_count())
            if not t:break
            t=(t-1)&c
    return W
def gamma(M):
    r=rank(M)
    f=[chains(M,tuple(j+1 for j in range(r-1) if t>>j&1)) for t in range(1<<(r-1))]
    return [sum(x*y for x,y in zip(w,f)) for w in weights(r)]
def quality(g):
    if len(g)==3:return float(Fraction(g[1]**2,4*g[0]*g[2])) if g[2] else float('inf')
    R=np.roots([float(Fraction(t,g[0])) for t in g[::-1]])
    if np.max(np.abs(R.imag))>1.e-6:return -1
    roots=sorted(abs(i.real) for i in R)
    return min(b/a for a,b in zip(roots,roots[1:]))
'''
Path('matsearch.py').write_text(src)
from matsearch import *
for q in (2,4,16):
    for M in (P(5,q),A(5,q),trunc(P(7,q),5),plus(P(4,q),U(3,8),5)):
        g=gamma(M)
        print(M,g,quality(g))
```
