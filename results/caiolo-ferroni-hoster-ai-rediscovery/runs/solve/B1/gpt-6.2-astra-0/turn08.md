```python
from math import comb
from functools import lru_cache as memo
from fractions import Fraction
import numpy as np
@memo(None)
def Q(n,k,q):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def solve(d,q,e,r):
    # rank-r truncation of e-fold elongation of PG(d-1,q)
    def pts(a):return (q**a-1)//(q-1)
    if pts(d)<r or d+e<r:return
    @memo(None)
    def span(a,k):
        return C(pts(a),k)-sum(Q(a,i,q)*span(i,k) for i in range(a))
    @memo(None)
    def free(a,k):
        return sum(Q(a,i,q)*span(i,k) for i in range(max(0,k-e+1),min(a,k)+1))
    # lower intervals either Boolean by size or elongated full subspace by dimension.
    # An old flat of nullity = e is classified as old; its restriction is Boolean.
    A=[(k,0,k) for k in range(min(r,d+e)) if free(d,k)]
    A+=[(i+e,1,i) for i in range(d) if pts(i)>=i+e and i+e<r]
    A.sort()
    A.append((r,1,d))
    n=len(A)
    K=[[0]*n for _ in A]; I=[[0]*n for _ in A]
    H=[]
    for h,(R,y,b) in enumerate(A):
        K[h][h]=I[h][h]=1
        for l,(k,t,a) in enumerate(A[:h]):
            if y:K[h][l]=Q(b,a,q) if t else free(b,a)
            else:K[h][l]=0 if t else C(R,k)
        for l in range(h):I[h][l]=-sum(K[h][j]*I[j][l] for j in range(l,h))
        p=[abs(I[h][0])]+[0]*max(R-1,0)
        for l in range(h):
            c=abs(I[h][l])
            for t in range(1,R-A[l][0]):
                for k,v in enumerate(H[l]):p[t+k]+=c*v
        H.append(p)
    h=H[-1]
    assert h==h[::-1]
    g=[]
    for i in range((r-1)//2+1):g.append(h[i]-sum(x*comb(r-1-2*j,i-j) for j,x in enumerate(g)))
    return h,g
def test(g):
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d<0
    roots=np.roots([float(Fraction(v*g[0]**(i-1),g[1]**i)) if i else 1 for i,v in enumerate(g)][::-1])
    return max(abs(x.imag/x.real) for x in roots)>1.e-6
def run():
    for r in range(5,24):
        for e in range(1,r-2):
            for d in (r-e,r-e+1,r,r+3):
                for q in (2,3,7,31,101,1009):
                    val=solve(d,q,e,r)
                    if val and test(val[1]):
                        print("found",d,q,e,r,val);return
        print("done",r,flush=True)
run()
```
