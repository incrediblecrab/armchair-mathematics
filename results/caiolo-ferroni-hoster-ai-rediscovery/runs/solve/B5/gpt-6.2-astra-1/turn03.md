```python
from math import comb,gcd
from functools import lru_cache
import itertools,random,time
import numpy as np
from sympy import Poly, symbols
x=symbols('x')
def make(r,z):
    # z[i,j] counts flats of type j inside a fixed flat of type i
    u=np.eye(len(r),dtype=object)
    for i,ri in enumerate(r):
        for j in range(i):
            if z[i,j]: u[i,:j+1]+=(-1)**(ri-r[j]+1)*z[i,j]*u[j,:j+1]
    return (r,z,u)
@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def basic(typ,r,n):
    z=np.zeros((r+1,r+1),dtype=object)
    for i in range(r+1):
        for j in range(i+1):
            z[i,j]=(ga(i,j,n) if typ=='G' else
                    (n**(i-j)*ga(i-1,j-1,n) if j else 1) if typ=='A' else
                    comb(n if i==r and j<r else i,j))
    return make(list(range(r+1)),z)
def prod(a,b):
    return ([i+j for i in a[0] for j in b[0]],np.kron(a[1],b[1]),np.kron(a[2],b[2]))
def tr(a,k):
    r,z,u=a
    if k==r[-1]:return a
    ids=[i for i,v in enumerate(r) if v<k]+[len(r)-1]
    sel=np.ix_(ids,ids)
    rr=[r[i] for i in ids[:-1]]+[k]
    z,u=z[sel],u[sel]; u[-1,:-1]=0
    for j in range(len(rr)-1):
        u[-1,:j+1]+=(-1)**(k-rr[j]+1)*z[-1,j]*u[j,:j+1]
    return rr,z,u
def H(a):
    r,z,u=a; h=[]
    for i,ri in enumerate(r):
        p=[0]*max(1,ri); p[0]=int(u[i,0])
        for j in range(i):
            d=ri-r[j]; m=int(u[i,j])
            if d<2 or not m:continue
            for k,v in enumerate(h[j]):
                for s in range(1,d):p[k+s]+=m*v
        h.append(p)
    return h[-1]
def gam(h):
    d=len(h)-1; assert h==h[::-1]
    g=h[:d//2+1]
    for i in range(len(g)):
        for j in range(i+1,len(g)):g[j]-=g[i]*comb(d-2*i,j-i)
    return g
def rr(g):
    if len(g)<3:return True
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    p=Poly.from_list(g[::-1],x)
    return p.count_roots(-float('inf'),0)==p.degree() or all(t.count_roots(-float('inf'),0)==t.degree() for t,e in p.sqf_list()[1])
for a in [basic('U',3,4),basic('G',5,2),basic('A',6,2)]:
    print('sample',H(a),gam(H(a)))
random.seed(3171); start=time.monotonic(); tests=0; tight=(1,None)
def pick():
    t=random.choice("UGA"); r=random.randrange(2,8)
    if t=='U': n=random.choice([r,r+1,2*r,10*r,100*r,10**5])
    else:n=random.choice([2,3,5,11,101,1009])
    return basic(t,r,n),(t,r,n)
while time.monotonic()-start<185 and tests<8000:
    a,aa=pick(); b,bb=pick()
    k=random.randint(5,min(9,a[0][-1]+b[0][-1])) if a[0][-1]+b[0][-1]>=5 else 4
    m=tr(prod(a,b),k); name=(aa,bb,k)
    if tests%4==0:
        c,cc=pick()
        k=random.randint(5,min(10,m[0][-1]+c[0][-1]))
        m=tr(prod(m,c),k);name=(name,cc,k)
    h=H(m);g=gam(h);tests+=1
    if len(g)==3:
        t=1-4*g[0]*g[2]/g[1]**2
        if t<tight[0]:tight=(t,(name,g))
    if not rr(g):
        print('COUNTEREXAMPLE',name,h,g);break
else: print('no failure',tests,'tightest quadratic',tight)
```
