```python
from math import comb,gcd
from functools import lru_cache
import random,time
@lru_cache(None)
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@lru_cache(None)
def entries(k,h,q,Q):
    out=[]
    for j in range(k+1):
        for g in range(min(h,j)+1):
            c=G(h,g,q)*sum((-1)**z*q**comb(z,2)*G(h-g,z,q)*G(k-g-z,j-g-z,Q) for z in range(min(h-g,j-g)+1))
            if c:out.append((j,g,c))
    return out
def model(u,v,w,q,Q,inter,cut):
    # Two projective geometries with the same w-plane W, with
    # complementary quotients U,V. The U geometry is over F_q and
    # the V geometry over F_Q. Include either no points in W (inter=0),
    # its q-rational points (1), or all its Q-rational points (2).
    types=[(d,e,k,h) for d in range(u+1) for e in range(v+1)
           for k,h,_ in entries(w,w,q,Q) if d+e+k<cut
           and (e or inter==2 or ((d or inter==1) and k==h) or not k)]
    types.append((u,v,w,w));ix={p:i for i,p in enumerate(types)}
    r=[d+e+k for d,e,k,h in types[:-1]]+[cut];B=[];H=[]
    for i,(d,e,k,h) in enumerate(types):
        b={i:1}
        for j,g,C in entries(k,h,q,Q):
            for f in range(d+1):
                m=C*G(d,f,q)*q**((h-g)*f)
                for a in range(e+1):
                    l=ix.get((f,a,j,g),i)
                    if l>=i:continue
                    n=m*G(e,a,Q)*Q**((k-j)*a)
                    for t,z in B[l].items():b[t]=b.get(t,0)-n*z
        B.append(b)
        hpol=[abs(b[0])]+[0]*max(0,r[i]-1);diff=[0]*(len(hpol)+1)
        for j,z in b.items():
            gap=r[i]-r[j]
            assert z*(-1)**gap>=0
            if gap>=2 and z:
                for t,c in enumerate(H[j]):
                    y=abs(z)*c;diff[t+1]+=y;diff[t+gap]-=y
        val=0
        for t in range(len(hpol)): val+=diff[t];hpol[t]+=val
        H.append(hpol)
    h=H[-1]; g=[]; a=h.copy(); d=len(a)-1
    for i in range(d//2+1):
        z=a[i];g.append(z)
        for j in range(d-2*i+1):a[j+i]-=z*comb(d-2*i,j)
    assert not any(a)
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
random.seed(719);start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<180:
    w=random.randint(1,6);u=random.randint(1,6);v=random.randint(1,6)
    if u+v+w<5:continue
    q=random.choice([2,4,8,64,256]);e=random.choice([1,2,3,4,8,16])
    args=(u,v,w,q,q**e,random.randrange(3),random.randint(5,u+v+w) if random.randrange(3)==0 else u+v+w)
    h,g=model(*args);n+=1
    if not rr(g):print("COUNTEREXAMPLE:",args,h,g);break
    d=len(g)-1
    for i in range(1,d):
        v=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
        if v<best[0]:best=v,(args,i)
else: print("checked",n,"best Newton ratio",best)
```
