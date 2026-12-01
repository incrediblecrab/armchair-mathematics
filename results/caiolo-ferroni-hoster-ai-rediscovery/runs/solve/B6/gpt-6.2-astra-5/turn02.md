```python
from pathlib import Path
Path('cfh_search.py').write_text('''
from functools import lru_cache
from math import comb, prod
import numpy as np
from itertools import product

# A type of flat records its rank and the counts of each type below it (including itself).
def pmd(s):
    return [(j, {i:prod(s[j]-s[h] for h in range(i))//prod(s[i]-s[h] for h in range(i)) for i in range(j+1)}) for j in range(len(s))]
def pg(r,q):
    return pmd([sum(q**h for h in range(i)) for i in range(r+1)])
def ag(r,q):
    return pmd([0]+[q**i for i in range(r)])
def un(r,n):
    if n==r: return pg(r,1)
    if r==1: return pg(1,1)
    return pmd(list(range(r))+[n])
def trunc(A,r):
    if A[-1][0]==r: return A
    B=[]; ix={}
    for i,(k,d) in enumerate(A):
        if k<r or i==len(A)-1:
            ix[i]=len(B)
            B.append((min(r,k),{ix[j]:v for j,v in d.items() if j in ix}))
    return B
def mul(A,B,r=None):
    if r is None: r=A[-1][0]+B[-1][0]
    ix={}; C=[]
    for i,(k,d) in enumerate(A):
        for j,(l,e) in enumerate(B):
            if k+l<r or (i==len(A)-1 and j==len(B)-1):
                ix[i,j]=len(C)
                C.append((min(r,k+l),{ix[a,b]:v*w for a,v in d.items() for b,w in e.items() if (a,b) in ix}))
    return C
@lru_cache(None)
def u(n):
    if n==0 or n==1: return (1,)
    a=list(u(n-1)) + [0]*(int(n%2==0))
    for j,b in enumerate(u(n-2)): a[j+1]-=b
    return tuple(a)
def gamma(A):
    G=[]
    for i,(k,d) in enumerate(A):
        if i==0: G.append([1]); continue
        last=(i==len(A)-1)
        n=k-int(last)
        g=[0]*(n//2+1)
        for j,v in d.items():
            if j==i: continue
            delta=k-A[j][0]
            t=v if delta%2 else -v
            for b,w in enumerate(u(delta-int(last))):
                for a,c in enumerate(G[j]): g[a+b] += t*w*c
        G.append(g)
    return G[-1]
def margin(g):
    if len(g)<3: return 1.
    if min(g)<=0: return -1
    # scale variable to balance extreme coefficients
    import math
    n=len(g)-1; h=(math.log(g[0])-math.log(g[-1]))/n
    a=[math.log(c)+i*h for i,c in enumerate(g)]
    z=np.roots([math.exp(v-max(a)) for v in reversed(a)])
    if any(abs(v.imag)>1e-6*abs(v) for v in z): return -max(abs(v.imag)/abs(v) for v in z)
    b=sorted(abs(v) for v in z)
    return min((v-w)/(v+w) for w,v in zip(b,b[1:]))
''')
from cfh_search import *
best=(1,None)
for r in [5,6,7,9,11]:
    for q in [2,13,101]:
        for s in [2,3,r-2,r]:
            for t in [r-s if r>s else 2,r]:
                if t<=0: continue
                A=pg(s,q)
                for desc,B in [('pg',pg(t,q)),('ag',ag(t,q)),('bool',un(t,t)),('uniform',un(t,q**2+t)),('bigpg',pg(t,q*q))]:
                    g=gamma(mul(A,B,r))
                    b=margin(g)
                    if b<best[0]: best=(b,(r,q,s,t,desc,g))
                    if b<0: print('candidate',best); raise SystemExit
print('closest:',best)
```
