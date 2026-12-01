```python
from math import comb
from functools import lru_cache
import numpy as np
from itertools import product

class Lat:
    def __init__(self,r,N):
        self.r=list(r); self.N=N
    def prod(self,B,cut):
        A=self
        cut=min(cut,A.r[-1]+B.r[-1])
        pairs=sorted((d+e,i,j) for i,d in enumerate(A.r) for j,e in enumerate(B.r) if d+e<cut)
        N = [[A.N[i][k]*B.N[j][l] for _,k,l in pairs]+[1] for _,i,j in pairs]+[[0]*len(pairs)+[1]]
        return Lat([d for d,_,_ in pairs]+[cut],N)
    def gamma(self):
        N=self.N;r=self.r;n=len(r);R=r[-1]
        U=[row[:] for row in N]
        for i in reversed(range(n)):
            for k in range(i+1,n):
                if (a:=N[i][k]):
                    for j in range(k,n): U[i][j]-=a*U[k][j]
            # row initially N, so undo its off-diagonal entries (we want I-Nstrict*U)
            for j in range(i+1,n): U[i][j]-=N[i][j]
        H=[[1]]
        for j in range(1,n):
            d=r[j];diff=[0]*(d+1);h=[]
            for i in range(j):
                k=d-r[i]
                if k<2 or not (a:=U[i][j]):continue
                a*=(-1)**k
                for l,f in enumerate(H[i]):
                    diff[l+1]+=a*f;diff[l+k]-=a*f
            a=0
            for l in range(d): a+=diff[l];h.append(a)
            h[0]+=(-1)**d*U[0][j]
            H.append(h)
        h=H[-1];assert h==h[::-1]
        g=[]
        for i in range((R-1)//2+1):
            g.append(h[i]-sum(c*comb(R-1-2*j,i-j) for j,c in enumerate(g)))
        return g
def homog(R,up):
    return Lat(range(R+1),[[up(i,j) if j>=i else 0 for j in range(R+1)] for i in range(R+1)])
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
def pg(R,q):return homog(R,lambda i,j:gauss(R-i,j-i,q))
def unif(R,n):return homog(R,lambda i,j:1 if j==R else comb(n-i,j-i))
def score(g):
    if len(g)==3:
        a,b,c=g
        return float((b*b-4*a*c)/(b*b))
    z=sorted(np.roots([c/max(g) for c in g[::-1]]),key=lambda x:x.real)
    if any(abs(x.imag)>1.e-7*abs(x) for x in z):return -1
    return min((abs((b-a)/(a+b)) for a,b in zip(z,z[1:])),default=1)**2

print("U(3,4), Boolean(5):",unif(3,4).gamma(),unif(5,5).gamma(),flush=True)
best=(2,None);count=0
for R in [5,6,7,8,9,10]:
    for s in range(2,R+1):
        for q in [2,5,31,1009]:
            for n in set([1,2,4,8,32,max(1,q**(s//2)),q**s]):
                if s+n<R:continue
                g=pg(s,q).prod(unif(min(n,R),n),R).gamma()
                sc=score(g);count+=1
                if sc<best[0]: best=(sc,(R,s,q,n,g))
                if sc<0: print("candidate",best);raise SystemExit
print("searched",count,"closest",best)
```

