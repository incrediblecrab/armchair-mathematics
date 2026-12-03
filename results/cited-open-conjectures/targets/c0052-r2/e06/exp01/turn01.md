```python
from tempfile import NamedTemporaryFile

source = r'''
from functools import cache
from math import comb
from collections import Counter
import numpy as np

@cache
def states(p):
    return tuple((i,j) for i in range(p//2+1)
                 for j in range((p//2-i)//2+1))

@cache
def index(p):
    return {ij:k for k,ij in enumerate(states(p))}

@cache
def binpair(h,k):
    return comb(h+k,k), (comb(h+k-1,k-1) if k else 0)

@cache
def matrix(p,r):
    # Rows: output gamma coordinates. Columns: input gamma coordinates.
    q=p+r
    ins,outs=states(p),states(q)
    M=np.zeros((len(outs),len(ins)),dtype=object)
    for row,(i,j) in enumerate(outs):
        h=2*i+1-q%2
        y=2*j+q%2
        z=q+1-h-y
        # A=x+uBC, B=y+uAC, C=z+uAB. k,l,m count expansions
        # of each type. Multivariate Lagrange gives the determinant
        # 1-Dx*Dy-Dx*Dz-Dy*Dz-2*Dx*Dy*Dz, with Di=ti/(1+ti).
        for k in range(max(0,(r-h+1)//2),r+1):
            a=h+2*k-r
            bx,dx=binpair(h,k)
            for l in range(max(0,(r-y+1)//2),r-k-max(0,(r-z+1)//2)+1):
                m=r-k-l
                b,c=y+2*l-r,z+2*m-r
                by,dy=binpair(y,l)
                bz,dz=binpair(z,m)
                val=bx*by*bz-dx*dy*bz-dx*by*dz-bx*dy*dz-2*dx*dy*dz
                M[row,index(p)[a//2,min(b,c)//2]]+=val
    # Input gamma -> ordinary coefficients, separately within each i.
    T=M.copy()
    for col,(i,j) in enumerate(ins):
        d=p//2-i
        for k in range(j+1,d//2+1):
            T[:,col]+=comb(d-2*j,k-j)*M[:,index(p)[i,k]]
    # Output ordinary -> gamma, by unitriangular elimination.
    for row,(i,j) in enumerate(outs):
        for k in range(j):
            T[row]-=comb(q//2-i-2*k,j-k)*T[index(q)[i,k]]
    assert T.min()>=0,(p,r)
    return T

points=((0,1),(1,19),(1,7),(1,3),(1,1),(2,1),(1,0))
def endpoint_matrix():
    E=np.zeros((len(states(55)),7),dtype=object)
    for j in range(7):
        for l,(a,b) in enumerate(points):
            E[index(55)[15,j],l]=(-1)**(l+j)*a**j*b**(6-j)
    return E

@cache
def possible(p):
    # The all-x monomial would put every vertex at even level.
    return [k for k,(i,j) in enumerate(states(p)) if not(p>0 and p%2==0 and 2*i==p)]

@cache
def anchors(p):
    # Gamma(i,0)=P_i(0)>0 for these coordinates for every composition.
    # Use a path ending in a star, with labels in breadth-first order.
    return [k for k in possible(p) if states(p)[k][1]==0]

def discharged(p,V):
    return np.all(V[possible(p),:]>=0,axis=0) & np.any(V[anchors(p),:]>0,axis=0)

def compositions(p):
    return 1 << max(0,p-1)
'''
with NamedTemporaryFile(mode="w",dir=".",prefix="schett19_",suffix=".py",delete=False) as f:
    f.write(source)
    print("module:",f.name,flush=True)
exec(source)

# (5,3), row 0 is an independent, directly enumerated check in the log.
check=matrix(5,3)@matrix(0,5)
assert [check[index(8)[0,j],0] for j in range(3)]==[1,174,286]
V=matrix(36,19).T@endpoint_matrix()
print("block 19 alone: (negative,zero,positive) oriented basis entries",flush=True)
for l,pt in enumerate(points):
    v=V[possible(36),l]
    print(pt,(sum(v<0),sum(v==0),sum(v>0)),bool(discharged(36,V)[l]))
pending=np.flatnonzero(~discharged(36,V))
depth1=Counter()
for r in range(1,37):
    p=36-r
    W=matrix(p,r).T@V[:,pending]
    rem=tuple(map(int,pending[~discharged(p,W)]))
    depth1[rem]+=compositions(p)
    print("preceding block",r,"unresolved separator indices",rem,"profiles",compositions(p))
assert sum(depth1.values())==2**35
print("one-level profile counts by unresolved set:",dict(depth1),flush=True)
```
