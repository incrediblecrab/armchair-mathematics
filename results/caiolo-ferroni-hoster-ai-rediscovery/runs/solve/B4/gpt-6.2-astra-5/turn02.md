```python
from pathlib import Path
src2='''
from itertools import product
from functools import lru_cache
import numpy as np
from dualsearch import *
@lru_cache(None)
def geomW(t,q,n):
    if n==0: return (1,)
    if t=='AG':
        return (1,)+tuple(v*q**(n-k-1) for k,v in enumerate(geomW('PG',q,n-1)))
    if t=='U':
        return tuple(comb(q,j) for j in range(n))+(1,)
    w=geomW('PG',q,n-1)
    return tuple((w[k-1] if k else 0)+q**k*(w[k] if k<n else 0) for k in range(n+1))
def rows(f):
    t,q,n=f
    return tuple(geomW('PG',1,j) if t=='U' and j<n else geomW(t,q,j) for j in range(n+1))

@lru_cache(None)
def invrows(f):
    W=rows(f); Q=[]
    for n,row in enumerate(W):
        q=[0]*(n+1);q[n]=1
        for k in range(n-1,-1,-1):
            q[k]=-sum(row[j]*Q[j][k] for j in range(k,n))
        Q.append(tuple(q))
    return tuple(Q)
def subs(u):
    return product(*(range(v+1) for v in u))
from math import prod
@lru_cache(None)
def prH(fs):
    if not fs: return (1,)
    n=sum(f[2] for f in fs);u=tuple(f[2] for f in fs)
    Q=[invrows(f)[-1] for f in fs]
    h=[0]*n
    for v in subs(u):
        j=sum(v)
        if j==n: continue
        z=prod(Q[k][i] for k,i in enumerate(v))*(-1)**(n-j)
        if j==0: h[0]=z
        if n-j<2: continue
        ff=tuple(sorted(('PG',1,i) if f[0]=='U' and i<f[2] else (f[0],f[1],i) for f,i in zip(fs,v) if i))
        a=prH(ff)
        for k,val in enumerate(times_t(a,n-j)): h[k]+=z*val
    return tuple(h)
def trH(fs, cap=None):
    fs=tuple(sorted(fs)); n=sum(f[2] for f in fs); cap=min(n,cap or n)
    Q=[invrows(f) for f in fs]
    W=[rows(f)[-1] for f in fs];u=tuple(f[2] for f in fs)
    # c[j][k] = sum over rank-k lower flats of H(flat) times aggregated signed inversion through rank j
    c=[[[] for k in range(j+1)] for j in range(cap)]
    for v in subs(u):
        k=sum(v)
        if k>=cap: continue
        ff=tuple(sorted(('PG',1,i) if f[0]=='U' and i<f[2] else (f[0],f[1],i) for f,i in zip(fs,v) if i))
        a=prH(ff)
        row=[1]
        for t,i in enumerate(v):
            row=np.convolve(np.array(row,dtype=object),np.array([W[t][j]*Q[t][j][i] for j in range(i,min(u[t]+1,i+cap-k))],dtype=object)).tolist()[:cap-k]
        for d,z in enumerate(row):
            c[k+d][k]=add(c[k+d][k],scale(list(a),z))
    res=[(1,)]
    for r in range(1,cap+1):
        h=[0]*r
        for k in range(r):
            a=[]
            for j in range(k,r): a=add(a,c[j][k])
            a=scale(a,(-1)**(r-k+1))
            if k==0:h[0]=a[0]
            for i,z in enumerate(times_t(a,r-k)): h[i]+=z
        res.append(h)
    return res
def quick(g):
    if len(g)<3:return True
    s=float(Fraction(g[-1],g[0]))**(-1/(len(g)-1))
    v=[float(Fraction(t,g[0]))*s**i for i,t in enumerate(g)]
    roots=np.roots(v[::-1])
    return max(abs(roots.imag))<0.00001
def check(fs):
    for r,h in enumerate(trH(fs)):
        if r<5:continue
        g=gamma(h)
        if not quick(g) and not real(g):
            print("FOUND",fs,r,g,h);return False
    return True
'''
Path('dualfam.py').write_text(src2)
from dualfam import *
for fs in [(('PG',2,3),('PG',1,3)),(('U',12,6),), (('PG',101,5),('AG',31,4))]:
    assert tuple(trH(fs)[-1])==prH(tuple(sorted(fs)))
import random,time
random.seed(9);start=time.time()
for i in range(1200):
    fs=[]
    for j in range(random.randint(2,3)):
        t=random.choice(['PG','AG','U'])
        n=random.randint(2,6)
        q=random.choice([2,3,7,23,127,997,65537]) if t!='U' else n+random.choice([1,3,12,100,10000])
        fs.append((t,q,n))
    if not check(fs) or time.time()-start>145:break
print(i,round(time.time()-start,1),prH.cache_info())
```
