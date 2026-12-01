```python
from math import comb, log
from functools import lru_cache as C
import numpy as np, sympy as sp

# Generic vector matroid with each coordinate vector present and m parallel
# graph edges per vertex pair, each edge a separately generic two-coordinate
# vector (hence parallel graph edges are NOT parallel matroid elements).
def search(A,B,a,b,c):
    @C(None)
    def tree(i,j):
        if not i:return 1 if j==1 else j**(j-2)*b**(j-1)
        if not j:return 1 if i==1 else i**(i-2)*a**(i-1)
        return c*(a*i+c*j)**(i-1)*(b*j+c*i)**(j-1)
    @C(None)
    def forest(i,j):
        if i+j==0:return (1,)
        p=[0]*(i+j)
        for u in range(i+1):
            for v in range(j+1):
                if (not u if i else not v):continue
                n=(comb(i-1,u-1)*comb(j,v) if i else comb(j-1,v-1))*tree(u,v)
                if n:
                    for k,w in enumerate(forest(i-u,j-v)):p[k+u+v-1]+=n*w
        return tuple(p)
    @C(None)
    def calc(i,j,l,r):
        if not r:return (1,),(1,)
        f=[0]*(r+2);h=f[:]
        for u in range(min(i,r-1)+1):
            for v in range(min(j,r-u-1)+1):
                m=comb(i,u)*comb(j,v)
                rows=forest(i-u,j-v)
                for k in range(min(r-u-v,len(rows)+l)):
                    n=m*sum(rows[k-t]*comb(l,t) for t in range(max(0,k+1-len(rows)),min(l,k)+1))
                    if not n:continue
                    d=r-u-v-k;w=(-1)**(1+d)*n
                    for t,z in enumerate(calc(u,v,k,r-d)[0]):
                        s=w*z;f[t]+=s;f[t+d+1]-=s;h[t+d]-=s
        for t in range(r):f[t+1]+=f[t]
        return tuple(f[:r+1]),tuple(f[t]+h[t] for t in range(r))
    best=(2,0)
    for r in range(5,A+B+1):
        p=list(calc(A,B,0,r)[1]);g=[]
        for i in range((r-1)//2+1):
            z=p[i];g.append(z)
            for k in range(r-2*i):p[k+i]-=z*comb(r-1-2*i,k)
        assert not any(p)
        if len(g)==3:v=(g[1]**2-4*g[0]*g[2])/g[1]**2
        else:
            logs=np.array([log(z) for z in g])
            logs-=np.arange(len(g))*((logs[-1]-logs[0])/(len(g)-1))
            rs=np.roots(np.exp(logs[::-1]-max(logs)))
            z=sorted(abs(i) for i in rs)
            v=-1 if any(i.imag for i in rs) else min(1-i/j for i,j in zip(z,z[1:]))
        if v<0:
            P=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
            if P.count_roots(-sp.oo,0)<P.degree():
                print('HIT',A,B,a,b,c,r,g,flush=True);raise SystemExit
        best=min(best,(v,r))
    return best
best=(2,None)
for n in [6,8,10,12,16,20]:
    for A in set([1,2,n//2,n//3]):
        for a,b,c in [(0,0,1),(0,0,1009),(0,1,1),(1,3,7),(1,7,101),(0,1,2**60),(1,2**60,1009),(7,7,1),(7,7,1009),(2**60,2**60,1)]:
            v,r=search(A,n-A,a,b,c)
            if v<best[0]:best=v,(A,n-A,a,b,c,r)
    print(n,best,flush=True)
```
