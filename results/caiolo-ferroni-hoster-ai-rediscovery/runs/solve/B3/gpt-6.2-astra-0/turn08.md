```python
from math import comb,log,gcd
from functools import cache
import random,time,itertools,numpy as np,sympy as sp

@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

# Two dense geometries (projective or affine), plus arbitrarily many generic points.
# F^* on lower flats; apply Prop 4.6 and 4.7 jointly at the truncation.
def counts(kind,n,j,q):
    if j>n: return 0
    if kind=='p':return G(n,j,q)
    if kind=='b':return comb(n,j)
    if kind=='a':return 1 if not j else G(n-1,j-1,q)*q**(n-j)

@cache
def kern(A,B,q,p,i,j,k):
    r=i+j+k
    if r==0:return (1,)
    z=[0]*(r+1)
    for a,b,c in itertools.product(range(i+1),range(j+1),range(k+1)):
        d=r-a-b-c
        if d==0: continue
        w=(-1)**(1+d)*counts(A,i,a,q)*counts(B,j,b,p)*comb(k,c)
        if not w: continue
        v=kern(A,B,q,p,a,b,c)
        for t,y in enumerate(v):
            u=y*w
            for l in range(t,t+d+1):z[l]+=u
    return tuple(z)
@cache
def basis(A,B,m,n,q,p,r):
    h=[[0]*r for k in range(r)]
    for i in range(min(m,r-1)+1):
        for j in range(min(n,r-1-i)+1):
            w=counts(A,m,i,q)*counts(B,n,j,p)
            for k in range(r-i-j):
                d=r-i-j-k
                for a,y in enumerate(kern(A,B,q,p,i,j,k)):
                    f=w*y*(-1)**(1+d)
                    for b in range(a,a+d):h[k][b]+=f
    g=[]
    for row in h:
        v=[]
        for i in range((r-1)//2+1):
            y=row[i];v.append(y)
            for j in range(r-2*i):row[i+j]-=y*comb(r-1-2*i,j)
        assert not any(row)
        g.append(v)
    return g
x=sp.Symbol("x")
def chk(g):
    ls=np.array(list(map(log,g)))
    a=np.exp(ls-ls[0]+np.arange(len(g))*(ls[0]-ls[-1])/(len(g)-1))
    z=np.roots(a[::-1])
    if max(abs(u.imag/u) for u in z)>1e-5:
        B=sp.Poly.from_list([a//gcd(*g) for a in g[::-1]],x).sqf_part()
        if B.count_roots(-sp.oo,0)<B.degree():return -1
    zz=sorted(map(abs,z));return min(b/a-1 for a,b in zip(zz,zz[1:]))
ct=0;random.seed(17);best={};start=time.monotonic()
while time.monotonic()-start<222:
    q=random.choice([3,11,101,1009]);p=random.choice([2,5,q,q*q,q**4])
    r=random.choice([5,6,7,8,9,10,12,14]);m=random.randint(0,r+3)
    n=random.choice([0,r-1,random.randint(2,r+2)])
    A=random.choice('pa'); B=random.choice('pa')
    l=basis(A,B,m,n,q,p,r)
    for _ in range(25):
        N=int(random.choice([1,2,5,0.2])*q**(random.randint(0,max(n,m,1)*3)/3))
        if m+n+N<r:continue
        g=[sum(comb(N,k)*y for k,y in enumerate(v)) for v in zip(*l)]
        score=chk(g);ct+=1
        if score<0: print('FOUND',A,B,m,n,q,p,r,N,g);raise SystemExit
        if score<best.get(r,(100,))[0]:best[r]=(score,(A,B,m,n,q,p,N))
    if basis.cache_info().currsize>300:basis.cache_clear();kern.cache_clear()
print(ct)
for r,k in sorted(best.items()):print(r,k)
```
