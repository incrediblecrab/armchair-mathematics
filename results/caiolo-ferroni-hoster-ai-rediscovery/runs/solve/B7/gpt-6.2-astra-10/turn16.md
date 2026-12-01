```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
from sympy import Poly, symbols
x=symbols('x')

# A framed bicircular matroid: columns e_i at all vertices, and m_ij
# generic columns e_i-t_e e_j per pair, with independent transcendentals.
# A flat has a zero block Z and a forest on its complement. Its
# restriction is the matroid on Z direct sum a free matroid on b edges.
def calc(M,r):
    n=len(M); V=(1<<n)-1
    vs=[tuple(i for i in range(n) if S>>i&1) for S in range(V+1)]
    # Spanning tree counts by splitting at the edge out of a distinguished
    # vertex along the path to a second distinguished vertex.
    tr=[0]*(V+1);forests=[[1]]
    for S in range(1,V+1):
        vert=vs[S]; a=vert[0];k=len(vert)
        if k==1:tr[S]=1
        else:
            b=vert[1];T=S^((1<<a)|(1<<b));u=T
            while True:
                A=u|(1<<a);B=S^A
                if tr[A] and tr[B]:tr[S]+=tr[A]*tr[B]*sum(M[a][v] for v in vs[B])
                if not u:break
                u=(u-1)&T
        F=[0]*k;T=S^(1<<a);u=T
        while True:
            B=u|(1<<a)
            if tr[B]:
                j=len(vs[B])-1
                for i,c in enumerate(forests[S^B]):F[i+j]+=c*tr[B]
            if not u:break
            u=(u-1)&T
        while len(F)>1 and not F[-1]:F.pop()
        forests.append(F)

    @lru_cache(None)
    def get(Z,b,top=False):
        R=r if top else len(vs[Z])+b
        if not R:return (1,)
        f=[0]*(R+1);h=[0]*(R+1);W=Z
        while True:
            v=len(vs[W])
            if v<R:
                F=forests[Z^W]
                counts=[0]*(len(F)+b)
                for j,a in enumerate(F):
                    for i in range(b+1):counts[j+i]+=comb(b,i)*a
                for j,m in enumerate(counts[:R-v]):
                    d=R-v-j;m*=(-1)**d
                    for i,c in enumerate(get(W,j)):
                        z=m*c;f[i]-=z
                        if i+d+1<=R:f[i+d+1]+=z
                        if top:h[i+d]+=z
            if not W:break
            W=(W-1)&Z
        for i in range(R):f[i+1]+=f[i]
        if top:return tuple(a+c for a,c in zip(f,h))[:-1]
        return tuple(f)
    h=list(get(V,0,True));p=h[:];g=[]
    for i in range((r-1)//2+1):
        a=p[i];g.append(a)
        for j in range(r-2*i):p[i+j]-=a*comb(r-1-2*i,j)
    assert not any(p) and min(g)>0
    return h,g
def test(g):
    d=len(g)-1;z=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*z) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if all(v.imag==0 and v.real<0 for v in rr):
        rr=sorted(-float(v.real)*exp(z) for v in rr)
        ok=True
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            t,v=(-((a*b)**0.5)).as_integer_ratio()
            if (-1)**j*sum(c*t**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
    p=Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d,0.
print("rank-3 Boolean plus two points on one line:",calc([[0,2,0],[2,0,0],[0,0,0]],3),flush=True)
rng=random.Random(938812);best=(1,None)
for k in range(350):
    n=rng.choice([5,6,7,7,8,8,9]);r=rng.randint(5,n)
    M=[[0]*n for _ in range(n)]
    p=rng.random(); power=rng.choice([1,2,5,12]);v=[rng.randrange(4) for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if rng.random()<p:M[i][j]=M[j][i]=rng.choice([1,3,10**(power*rng.randrange(4)),10**(power*(v[i]+v[j]))])
    h,g=calc(M,r);ok,gap=test(g)
    if not ok:print("HIT",M,r,h,g);break
    if gap<best[0]:best=(gap,(r,n))
else:print("350 exact checks of truncated framed bicircular geometries passed; smallest relative root gap:",best)
```
