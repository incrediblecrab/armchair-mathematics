```python
from math import comb,gcd
from functools import lru_cache
import random,time
@lru_cache(None)
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

# PG(r-1,q) plus all points of PG(w-1,Q) in its rational w-plane, Q=q**e.
@lru_cache(None)
def cnt(k,h,j,g,q,Q):
    if g>j or g>h or j>k:return 0
    return G(h,g,q)*sum((-1)**z*q**comb(z,2)*G(h-g,z,q)*G(k-g-z,j-g-z,Q) for z in range(min(h-g,j-g)+1))
def model(p,w,q,e,t):
    Q=q**e
    types=[(d,k,h) for d in range(p+1) for k in range(w+1) for h in range(k+1)
           if d+k<t and cnt(w,w,k,h,q,Q)>0]+[(p,w,w)]
    r=[k+d for d,k,h in types[:-1]]+[t]
    D=[{i:n for i,(f,j,g) in enumerate(types) if f<=d and (c:=cnt(k,h,j,g,q,Q)) and
        (n:=G(d,f,q)*c*q**((h-g)*f))} for d,k,h in types]
    return r,D
def calc(A):
    r,D=A;B=[];H=[]
    for i,d in enumerate(D):
        b={i:1}
        for j,c in d.items():
            if j<i:
                for t,v in B[j].items():b[t]=b.get(t,0)-v*c
        assert all((-1)**(r[i]-r[j])*v>=0 for j,v in b.items())
        B.append(b)
        h=[abs(b[0])]+[0]*max(0,r[i]-1);dh=[0]*(len(h)+1)
        for j,v in b.items():
            gap=r[i]-r[j]
            if gap>=2 and v:
                for k,c in enumerate(H[j]):
                    z=c*abs(v);dh[k+1]+=z;dh[k+gap]-=z
        z=0
        for k in range(len(h)): z+=dh[k];h[k]+=z
        H.append(h)
    h=H[-1]; g=[]; a=h.copy(); d=len(a)-1
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1):a[j+i]-=v*comb(d-2*i,j)
    assert not any(a) and min(g)>=0,(h,g)
    return h,g
def rr(g):
    a=g[::-1]
    while a and not a[0]:a.pop(0)
    if len(a)<=2:return True
    b=[v*(len(a)-1-i) for i,v in enumerate(a[:-1])]
    while len(b)>1:
        h=a
        for _ in range(2):
            c=h[0];h=[v*b[0]-(b[i]*c if i<len(b) else 0) for i,v in enumerate(h)][1:]
            t=gcd(*h) if h else 1
            if t>1:h=[v//t for v in h]
        if h[0]>=0:
            if not h[0]:
                import sympy as sp
                p=sp.Poly.from_list(g[::-1],sp.Symbol('x'))
                return sum(k*f.count_roots(-sp.oo,0) for f,k in p.sqf_list()[1])==p.degree()
            return False
        a,b=b,[-v for v in h]
    return True
random.seed(17173);start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<180:
    w=random.randint(2,9);p=random.randint(1,8)
    if w+p<5:continue
    q=random.choice([2,4,8,64,256]);e=random.choice([2,3,4,8,16,32])
    t=random.randint(5,w+p) if random.randrange(3)==0 else w+p
    args=(p,w,q,e,t);h,g=calc(model(*args));n+=1
    if not rr(g):print("COUNTEREXAMPLE:",args,h,g);break
    d=len(g)-1
    for i in range(1,d):
        v=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
        if v<best[0]:best=v,(args,i)
else: print("checked",n,"best Newton ratio",best)
```
