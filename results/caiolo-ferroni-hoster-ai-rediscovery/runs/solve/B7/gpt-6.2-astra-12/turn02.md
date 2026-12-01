```python
from pathlib import Path
src = '''
from math import comb, prod
import numpy as np
from itertools import product
from functools import lru_cache

# Z[t][s] counts flats of type s below one specified flat of type t.
def boolean(n):
    return list(range(n+1)), [[comb(i,j) for j in range(i+1)] for i in range(n+1)]

def qbin(n,k,q):
    if not 0<=k<=n: return 0
    k=min(k,n-k)
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))

def pg(n,q):
    return list(range(n+1)), [[qbin(i,j,q) for j in range(i+1)] for i in range(n+1)]

def ag(n,q):
    return list(range(n+1)), [[1]+[q**(i-j)*qbin(i-1,j-1,q) for j in range(1,i+1)] for i in range(n+1)]

def trunc(M,r):
    R,Z=M
    if r==R[-1]: return M
    if r==0: return boolean(0)
    assert 0<r<R[-1]
    inds=[i for i in range(len(R)) if R[i]<r]+[len(R)-1]
    return [R[i] for i in inds[:-1]]+[r], [[Z[i][j] for j in inds if j<=i] for i in inds]

def uniform(r,n):
    if r==0: return boolean(0)
    R,Z=boolean(r)
    Z[-1]=[comb(n,j) for j in range(r)]+[1]
    return R,Z

def dsum(M,N,cap=None):
    R,A=M; S,B=N
    mx=R[-1]+S[-1]
    if cap is None: cap=mx
    assert 0<cap<=mx
    top=(len(R)-1,len(S)-1)
    inds=sorted(((i,j) for i in range(len(R)) for j in range(len(S)) if R[i]+S[j]<cap),key=lambda p:R[p[0]]+S[p[1]])+[top]
    return ([R[i]+S[j] for i,j in inds[:-1]]+[cap],
        [[A[i][k]*B[j][l] if k<=i and l<=j else 0 for k,l in inds[:t+1]] for t,(i,j) in enumerate(inds)])

def chow(M):
    R,Z=M
    H=[]; U=[]
    for t,(d,zt) in enumerate(zip(R,Z)):
        row=[0]*t+[1]
        for s,z in enumerate(zt[:-1]):
            if z:
                for k,u in enumerate(U[s]):
                    row[k]-=z*u
        U.append(row)
        a=[(-1)**d *row[0]]+[0]*max(0,d-1)
        for s,u in enumerate(row[:-1]):
            gap=d-R[s]
            if u and gap>=2:
                w=(-1)**gap*u
                for j,h in enumerate(H[s]):
                    for i in range(1,gap):
                        a[i+j]+=h*w
        assert a==a[::-1], (R,t,a)
        H.append(a)
    return H[-1]

def gamma(h):
    d=len(h)-1; g=[]
    for k in range(d//2+1):
        g.append(h[k]-sum(c*comb(d-2*j,k-j) for j,c in enumerate(g)))
    return g

def test(M):
    h=chow(M); g=gamma(h)
    assert min(g)>=0 and g[0]>0
    if len(g)<3: return None
    if len(g)==3: return (g[1]**2/(4*g[0]*g[2]) if g[2] else float("inf"))
    return np.roots(np.array([c/g[0] for c in g[::-1]]))

if __name__=="__main__":
    for M in (uniform(3,4),boolean(5),pg(5,2),pg(5,101),ag(5,3),dsum(uniform(2,8),uniform(3,12))):
        h=chow(M); print(h,gamma(h),test(M))
'''
path=Path("cfh_matroid_search.py")
with path.open("x") as f: f.write(src)
exec(compile(src,str(path),"exec"))
```
