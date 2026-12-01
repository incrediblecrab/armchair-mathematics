```python
from pathlib import Path
src = r'''
from math import comb
from functools import cache
from itertools import product
from fractions import Fraction
import numpy as np
@cache
def gb(n,k,q):
    if k==0 or k==n:return 1
    if k<0 or k>n:return 0
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
# A geometry is a list of (rank, counts of proper subflats by type).
def homog(r,N):
    return [(j,{i:N(j,i) for i in range(j)}) for j in range(r+1)]
def pg(r,q):
    return homog(r,lambda j,i:gb(j,i,q))
def ag(r,q):
    return homog(r,lambda j,i:q**(j-i)*gb(j-1,i-1,q) if i else 1)
def unif(r,n):
    return homog(r,lambda j,i:comb(n if j==r else j,i))
def prodtr(A,B,r=None):
    if r is None:r=A[-1][0]+B[-1][0]
    types=sorted(((i,j) for i,(u,_) in enumerate(A) for j,(v,_) in enumerate(B) if u+v<r),key=lambda p:A[p[0]][0]+B[p[1]][0])
    ids={p:k for k,p in enumerate(types)}
    T=[]
    for i,j in types+[(len(A)-1,len(B)-1)]:
        k=len(T)
        z={ids[s,t]:n*m for s,n in (A[i][1]|{i:1}).items() for t,m in (B[j][1]|{j:1}).items() if (s,t) in ids and ids[s,t]<k}
        T.append((A[i][0]+B[j][0] if k<len(types) else r,z))
    return T
def trunc(A,r):
    return prodtr(A,unif(0,0),r)
def chow(A):
    B=[]; H=[]
    for i,(r,z) in enumerate(A):
        m={i:1}
        for j,n in z.items():
            for a,b in B[j].items():m[a]=m.get(a,0)-n*b
        B.append(m)
        if not r:H.append([1]);continue
        h=[abs(m[0])]+[0]*(r-1)
        for j,b in m.items():
            d=r-A[j][0]
            if d<2:continue
            for k,c in enumerate(H[j]):
                for e in range(1,d):h[k+e]+=abs(b)*c
        H.append(h)
    return H[-1]
def gamma(h):
    d=len(h)-1
    g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
def margins(g):
    if min(g)<=0:return (float('nan'),0)
    if len(g)==3:return (float(Fraction(g[1]**2,4*g[0]*g[2]))-1,2)
    if len(g)<3:return (float('inf'),0)
    # Normalize variable so linear coefficient is 1.
    a=[float(Fraction(c*g[0]**(i-1),g[1]**i)) if i else 1 for i,c in enumerate(g)]
    roots=sorted(np.roots(a[::-1]),key=lambda v:v.real)
    if max(abs(x.imag/x.real) for x in roots)>1e-6:return (-max(abs(x.imag/x.real) for x in roots),0)
    return (min(abs((x-y)/(x+y)) for x,y in zip(roots,roots[1:])),1)
'''
Path('dc_search.py').write_text(src)
from dc_search import *
print(chow(unif(3,4)),chow(pg(5,2)))
best={}
for r in (5,6,7,9,12):
 for q in (2,7,101,10007):
  for d in (r,r-2,(r+1)//2):
   for fam,G in [('g',pg),('a',ag)]:
    A=G(d,q)
    for n in (r,r*q,r*q**2,q**((r+1)//2),q**r):
     for t in (r,min(r,max(1,r-d)),max(2,r//2)):
      if d+t<r:continue
      h=chow(prodtr(A,unif(t,n),r))
      g=gamma(h); score,typ=margins(g)
      if typ==0 and score<0: print('CANDIDATE',r,q,d,fam,n,t,h);raise SystemExit
      if score<best.get(r,(999,))[0]:best[r]=(score,q,d,fam,n,t)
print(best)
```
