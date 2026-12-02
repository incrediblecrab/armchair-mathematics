```python
from math import prod, comb
from functools import cache

@cache
def G(q,n,j):
    if not 0 <= j <= n:
        return 0
    return prod(q**(n-a)-1 for a in range(j)) // prod(q**a-1 for a in range(1,j+1))

def from_definitions(r,q,n,k=None,m=None):
    assert (k is None) != (m is None)
    # Z[i,j] is the number of rank-j flats above a fixed rank-i flat.
    # This depends only on i, so rank-row sums commute with convolution.
    Z = [[0]*(r+1) for _ in range(r+1)]
    for i in range(r+1):
        for j in range(i,r+1):
            if i==j or j==r:
                v=1
            elif i:
                v=G(q,n-i,j-i)
            elif m is None:
                v=G(q,n,j)-G(q,k,j)
            else:
                v=G(q,n,j)-G(q,n-2,j)-(q+1-m)*(G(q,n-1,j)-G(q,n-2,j))
            Z[i][j]=v
    U=[[int(i==j) for j in range(r+1)] for i in range(r+1)]
    for i in range(r+1):
        for j in range(i+1,r+1):
            U[i][j]=-sum(U[i][a]*Z[a][j] for a in range(i,j))
    # chi^rev = mu^rev * zeta; twist, divide by x-1, and take minus the inverse.
    H=[None]*r+[[1]]
    for i in reversed(range(r)):
        h=[0]*(r-i)
        for j in range(i+1,r+1):
            c=[(-1)**(j-i)*U[i][a]*Z[a][j] for a in range(i,j+1)]
            assert sum(c)==0
            for b in range(j-i):
                coef=sum(c[b+1:])
                for t,v in enumerate(H[j]):
                    h[b+t]+=coef*v
        H[i]=h
    rem=H[0].copy()
    g=[]
    for i in range((r-1)//2+1):
        g.append(rem[i])
        for j in range(r-2*i):
            rem[i+j]-=g[-1]*comb(r-1-2*i,j)
    assert not any(rem)
    return tuple(H[0]),tuple(g)

def sign_certificate(q,g):
    d=len(g)-1
    def at(a,b):
        return sum(v*a**i*b**(d-i) for i,v in enumerate(g))
    if d==2:
        return g[0],-at(-2*q,5),g[-1]
    return g[0],-at(-q*q,3*(q+1)),at(-q,1),g[-1]

known={(6,'pencil'):(9765,81252,78335),
       (6,'flat'):(1220625,7585140,5417283),
       (7,'pencil'):(615195,6600833,11353866,1747565),
       (7,'flat'):(155644335,1315348445,1754115266,211139865)}
for r in (6,7):
    N=0
    for q in (2,3,4,5,7,8,9,16,31):
        for n in range(r,r+5):
            for k in range(n):
                h,g=from_definitions(r,q,n,k=k)
                v=sign_certificate(q,g)
                assert min(v)>0
                N+=1
                if (q,n,k)==(2,r+1,r-1):
                    assert g==known[r,'flat']
                    print('flat (r,q,n,k)',(r,q,n,k),'H ascending',h,'sign certificate',v)
        for m in range(2,q+2):
            h,g=from_definitions(r,q,r,m=m)
            v=sign_certificate(q,g)
            assert min(v)>0
            N+=1
            if (q,m)==(2,2):
                assert g==known[r,'pencil']
                print('pencil (r,q,m)',(r,q,m),'H ascending',h,'sign certificate',v)
    print('rank',r,'direct incidence-algebra checks',N)
```
