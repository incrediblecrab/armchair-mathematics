```python
from math import comb,gcd
from functools import lru_cache
import random,time
@lru_cache(None)
def gaussian(n,k,q):
    if k==0 or k==n:return 1
    return gaussian(n-1,k-1,q)+q**k*gaussian(n-1,k,q)

# A q-Schubert matroid on the points of PG(n-1,q). Each W_i has
# prescribed rank k_i, and X has rank min_i(k_i+dim X-dim(X intersect W_i)).
def schubert(ns,ks,q):
    types=[]
    def visit(i,p,x,full,loss):
        if i==len(ns):
            types.append((p,sum(p)-loss));return
        for y in range(ns[i]+1):
            t=x+y;still=full and y==ns[i]
            if still:visit(i+1,p+(y,),t,True,t-ks[i])
            elif t-ks[i]<loss:visit(i+1,p+(y,),t,False,loss)
    visit(0,(),0,True,0)
    if len(types)>700:return
    types.sort(key=lambda t:(t[1],t[0]))
    r=[a for _,a in types];B=[];H=[]
    for i,(p,R) in enumerate(types):
        b={i:1}
        for j,(v,_) in enumerate(types[:i]):
            if any(k>n for k,n in zip(v,p)):continue
            u=1;s=e=0
            for k,n in zip(v,p):
                e+=k*s;s+=n-k;u*=gaussian(n,k,q)
            u*=q**e
            for k,c in B[j].items():b[k]=b.get(k,0)-u*c
        B.append(b)
        h=[abs(b[0])]+[0]*max(0,R-1);dh=[0]*(len(h)+1)
        for j,v in b.items():
            gap=R-r[j]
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
random.seed(1673);start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<180:
    m=random.randint(2,5);ds=[random.randint(1,5) for i in range(m)];ks=[sum(ds[:i+1]) for i in range(m)]
    if not 5<=ks[-1]<=17:continue
    ns=[d+random.choice([0,1,2,4,8]) for d in ds];q=random.choice([2,4,8,64,256])
    res=schubert(ns,ks,q)
    if not res:continue
    h,g=res;n+=1
    if not rr(g):print("COUNTEREXAMPLE:",ns,ks,q,h,g);break
    d=len(g)-1
    for i in range(1,d):
        if g[i-1]*g[i+1]:
            v=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
            if v<best[0]:best=v,(ns,ks,q,i)
else: print("checked",n,"best Newton ratio",best)
```
