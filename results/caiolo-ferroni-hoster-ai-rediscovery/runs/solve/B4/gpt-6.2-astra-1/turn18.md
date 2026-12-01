```python
from math import comb,gcd
from functools import lru_cache
import random,time
@lru_cache(None)
def G(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def split(n,l,j,s,q):
    if not (0<=s<=min(l,j) and j-s<=n-l):return 0
    return G(l,s,q)*G(n-l,j-s,q)*q**((l-s)*(j-s))
def model(p,w,v,q,Q,kcut):
    # Outside W: PG(p+w-1,q) \ W. Inside W: PG(w-1,Q) \ V.
    # A Q-subspace of W is classified by (dimension, dim intersect V,
    # q-rational dimension, q-rational dim intersect V).
    @lru_cache(None)
    def sub(n,l,h,t):
        out={}
        for j in range(n+1):
            for s in range(max(0,j-n+l),min(j,l)+1):
                for g in range(min(h,j),-1,-1):
                    for z in range(max(0,g-h+t),min(g,s,t)+1):
                        num=split(h,t,g,z,q)*split(n-g,l-z,j-g,s-z,Q)
                        for (J,S,H,T),m in out.items():
                            if J==j and S==s and H>g:num-=m*split(H,T,g,z,q)
                        if num:out[j,s,g,z]=num
        return out
    K=sub(w,v,w,v)
    types=[(d,b) for d in range(p+1) for b in sorted(K)
           if d+b[0]<kcut and (b[0]>b[1] or b[0]==0 or (d and b[0]==b[2]))]
    types.append((p,(w,v,w,v)))
    r=[d+b[0] for d,b in types[:-1]]+[kcut];ix={u:i for i,u in enumerate(types)}
    B=[];H=[]
    for i,(d,b) in enumerate(types):
        row={i:1}
        for u,m in sub(*b).items():
            for f in range(d+1):
                j=ix.get((f,u),-1)
                if j<0 or j>=i:continue
                cnt=m*G(d,f,q)*q**((b[2]-u[2])*f)
                for k,vv in B[j].items():row[k]=row.get(k,0)-cnt*vv
        B.append(row)
        h=[abs(row[0])]+[0]*max(0,r[i]-1);dh=[0]*(len(h)+1)
        for j,vv in row.items():
            gap=r[i]-r[j]
            assert vv*(-1)**gap>=0
            if gap>=2 and vv:
                for k,c in enumerate(H[j]):
                    z=c*abs(vv);dh[k+1]+=z;dh[k+gap]-=z
        z=0
        for k in range(len(h)): z+=dh[k];h[k]+=z
        H.append(h)
    h=H[-1]; g=[]; a=h.copy(); d=len(a)-1
    for i in range(d//2+1):
        vv=a[i];g.append(vv)
        for j in range(d-2*i+1):a[j+i]-=vv*comb(d-2*i,j)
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
random.seed(173);start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<180:
    w=random.randint(2,7);p=random.randint(1,7)
    if w+p<5:continue
    q=random.choice([2,4,8,64,256]);e=random.choice([2,3,4,8,16])
    args=(p,w,random.randrange(w),q,q**e,random.randint(5,w+p) if random.randrange(3)==0 else w+p)
    h,g= model(*args);n+=1
    if not rr(g):print("COUNTEREXAMPLE:",args,h,g);break
    d=len(g)-1
    for i in range(1,d):
        v=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
        if v<best[0]:best=v,(args,i)
else: print("checked",n,"best Newton ratio",best)
```
