```python
from pathlib import Path
import tempfile
p = Path(tempfile.mkdtemp(prefix="dualchow_")) / "chowsearch.py"
p.write_text('''
from math import comb
from functools import lru_cache
import numpy as np
from itertools import product
from fractions import Fraction
from math import log

# A profile lists (rank, counts of strict subflats by profile index).
# Top is last; the unique rank-zero type is first.
def homog(counts):
    return [(j,{i:int(counts(i,j)) for i in range(j)}) for j in range(len(counts))]

def B(n):
    return [(j,{i:comb(j,i) for i in range(j)}) for j in range(n+1)]

@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def PG(n,q):
    return [(j,{i:gauss(j,i,q) for i in range(j)}) for j in range(n+1)]

def AG(n,q):
    return [(j,{i:(q**(j-i)*gauss(j-1,i-1,q) if i else 1) for i in range(j)}) for j in range(n+1)]

def trunc(A,r):
    if r==A[-1][0]: return A
    assert 0<r<A[-1][0]
    idx=[i for i,(k,_) in enumerate(A) if k<r]+[len(A)-1]
    ix={a:b for b,a in enumerate(idx)}
    return [(min(r,A[j][0]),{ix[i]:c for i,c in A[j][1].items() if i in ix}) for j in idx]

def prod(A,B,r=None):
    R=A[-1][0]+B[-1][0]
    r=R if r is None else r
    pairs=[(i,j) for i,(k,_) in enumerate(A) for j,(l,_) in enumerate(B) if k+l<r]+[(len(A)-1,len(B)-1)]
    idx={a:b for b,a in enumerate(pairs)}
    out=[]
    for i,j in pairs:
        co={idx[h,l]:c*d for h,c in (A[i][1]|{i:1}).items() for l,d in (B[j][1]|{j:1}).items() if (h,l) in idx and (h,l)!=(i,j)}
        out.append((min(r,A[i][0]+B[j][0]),co))
    return out

def hpoly(A):
    # F = dual right augmented. CFH 4.6 by last flat, 4.7 by reversal:
    # x H_j = sum_i (-1)^(r_j-r_i) Z_ij F_i, including the diagonal.
    fs=[[1]]
    if len(A)==1: return [1]
    for j,(r,c) in enumerate(A[1:],1):
        diff=[0]*(r+2)
        for i,z in c.items():
            d=r-A[i][0]
            m=(-1 if d%2==0 else 1)*z
            for k,v in enumerate(fs[i]):
                a=m*v
                diff[k]+=a
                diff[k+d+1]-=a
        f=[]; v=0
        for a in diff[:-1]:
            v+=a; f.append(v)
        fs.append(f)
    h=fs[-1][:]
    for i,z in A[-1][1].items():
        m=(-1)**(r-A[i][0])*z
        for k,v in enumerate(fs[i]): h[k]+=m*v
    assert h[0]==0 and h[1:]==h[:0:-1]
    return h[1:]

def gamma(h):
    d=len(h)-1
    g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(v*comb(d-2*k,j-k) for k,v in enumerate(g)))
    return g

def score(g):
    g=g[:]
    while len(g)>1 and not g[-1]: g.pop()
    if len(g)<3: return 100.
    # relative distance between consecutive root moduli; negative for nonreal
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    v=[float(np.exp(log(a)+i*s-log(g[0]))) if a else 0 for i,a in enumerate(g)]
    roots=np.roots(v[::-1])
    if max(abs(x.imag/x) for x in roots)>1.e-6: return -max(abs(x.imag/x) for x in roots)
    return min(np.diff(np.sort(np.log(abs(roots)))))
''')
print(p)
import sys
sys.path.insert(0,str(p.parent))
from chowsearch import *
for A in (B(5),trunc(B(4),3),PG(6,7),prod(AG(5,3),PG(2,7),6)):
    h=hpoly(A)
    print(h,gamma(h),score(gamma(h)))
```

