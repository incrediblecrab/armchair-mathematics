```python
from pathlib import Path
src = r'''
from math import comb
from itertools import product
from functools import lru_cache
import numpy as np
from sympy import Poly, symbols, Rational
X=symbols('x')

# A type records (rank, counts of strict lower elements of each type).
# Unique bottom and top; top rank may be zero.
def ranked(rows):
    return [(i,{j:n for j,n in enumerate(row) if n}) for i,row in enumerate(rows)]

def uni(r,n):
    if r==0:return ranked([[]])
    return ranked([[comb(i,j) for j in range(i)] for i in range(r)] +
                  [[comb(n,j) for j in range(r)]])

@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def pg(r,q):
    return ranked([[gauss(i,j,q) for j in range(i)] for i in range(r+1)])

def prod(A,B):
    C=[]
    n=len(B)
    for i,(r,lo) in enumerate(A):
        for j,(s,low) in enumerate(B):
            dic={u*n+v:a*b for u,a in (lo|{i:1}).items() for v,b in (low|{j:1}).items() if (u,v)!=(i,j)}
            C.append((r+s,dic))
    return C

def trunc(A,r):
    if r>=A[-1][0]:return A
    if r==0:return [(0,{})]
    inds=[i for i,(s,_) in enumerate(A) if s<r]+[len(A)-1]
    ids={i:j for j,i in enumerate(inds)}
    return [(min(s,r),{ids[k]:v for k,v in dic.items() if k in ids}) for s,dic in (A[i] for i in inds)]

def polys(A):
    fs=[]
    h=None
    for i,(r,dic) in enumerate(A):
        if r==0:
            fs.append([1]);h=[1];continue
        f=[0]*(r+1)
        h=[0]*(r+1)
        for k,m in dic.items():
            d=r-A[k][0]
            m*=(-1)**d
            # difference-array accumulation for -m*(1+...+x^d)*fs[k]
            for j,c in enumerate(fs[k]):
                f[j]-=m*c
                if j+d+1<=r:f[j+d+1]+=m*c
                h[j+d]+=m*c
        for j in range(1,r+1):f[j]+=f[j-1]
        fs.append(f)
        h=[a+b for a,b in zip(f,h)][:-1]
    return h,fs[-1]

def gamma(h):
    p=list(h); d=len(p)-1; g=[]
    for i in range(d//2+1):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    assert not any(p)
    return g

def isbad(g):
    if len(g)<3:return False
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    g=[int(z) for z in g]
    while g and not g[-1]:g.pop()
    if len(g)<3:return False
    # scale to balance magnitudes
    from math import log,exp
    scal=(log(g[0])-log(g[-1]))/(len(g)-1)
    co=[exp(log(z)-log(g[0])+i*scal) if z else 0 for i,z in enumerate(g)]
    roots=np.roots(co[::-1])
    if max(abs(z.imag) for z in roots)>1e-6:
        p=Poly.from_list(g[::-1],X)
        return sum(mult for _,mult in p.intervals())<p.degree()
    return False
'''
Path('dualsearch.py').write_text(src)
from dualsearch import *
for P in [uni(3,4),pg(3,2),prod(uni(2,7),pg(3,3))]:
    h,f=polys(P);print(h,gamma(h),f)
```

