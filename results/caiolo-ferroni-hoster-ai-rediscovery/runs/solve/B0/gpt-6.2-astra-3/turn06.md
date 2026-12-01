```python
from math import comb,log,exp
from functools import lru_cache
import random,numpy as np,time
@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def base(r,n,q):
    return tuple(range(r+1)),[{j:(gb(n if i==r else i,j,q) if j<i else 1) for j in range(i+1)} for i in range(r+1)]
def mix(P,Q,r,tw=1,delcore=False):
    a,B=P;b,C=Q
    L=[(i,j) for i in range(len(a)) for j in range(len(b)) if a[i]+b[j]<r and not(delcore and i and not j)]+[(len(a)-1,len(b)-1)]
    idx={v:i for i,v in enumerate(L)}
    return [a[i]+b[j] for i,j in L[:-1]]+[r],[{idx[k,l]:u*v*tw**((a[i]-a[k])*b[l]) for k,u in B[i].items() for l,v in C[j].items() if (k,l) in idx} for i,j in L]
def calc(P):
    a,B=P; h=[]
    for i,b in enumerate(B):
        if i==0: h.append([1]);continue
        r=a[i]; D=[0]*(r+2)
        for j,c in b.items():
            if j==i:continue
            d=r-a[j];c*=(-1)**(d+1)
            for k,t in enumerate(h[j]):
                v=c*t;D[k]+=v;D[k+d+1]-=v
        for k in range(1,r+1): D[k]+=D[k-1]
        h.append(D[:r+1])
    v=h[-1][:]
    for j,c in B[-1].items():
        if j==len(a)-1:continue
        for k,t in enumerate(h[j]):v[k]+=(-1)**(a[-1]-a[j])*c*t
    d=len(v)-2;g=[]
    for j in range(d//2+1):g.append(v[j+1]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return g
def metric(g,show=False):
    if len(g)<3:return 1
    d=len(g)-1;ls=(log(g[0])-log(g[-1]))/d
    arr=np.array([exp(log(v)+ls*i-log(g[0])) for i,v in enumerate(g)])
    R=np.roots(arr[::-1])
    if show:print("scaled roots",R,"logscale",ls)
    if max(abs(x.imag/x) for x in R)>1e-6:return -max(abs(x.imag/x) for x in R)
    z=sorted(abs(x) for x in R)
    return min((v-u)/v for u,v in zip(z,z[1:]))
def AG(r,n,q):
    return list(range(r+1)),[{j:(1 if j in (0,i) else q**((n if i==r else i)-j)*gb((n if i==r else i)-1,j-1,q)) for j in range(i+1)} for i in range(r+1)]
def get(a,n,p,af,k,q,r,dc):
    P=(AG if af else base)(a,n,p)
    return calc(mix(base(k,k,q),P,r,q,dc))
for z in [2,16,256,65536]:
    print("double affine",z,metric(get(6,9,z,1,10,z,11,1),True))
# scan comparable field sizes, simple projective cones over (truncated) geometries
random.seed(123)
best=(2,None);start=time.monotonic()
for it in range(45000):
    a=random.randint(2,9); n=random.choice([a,a,a+1,a+2,a+5])
    k=random.randint(1,10);r=random.randint(5,min(15,a+k)) if a+k>=5 else 0
    if not r:continue
    q=random.choice([2,4,8,16,64,256,1024,65536]);p=random.choice([q,q,q,max(2,q//2),q*2,2,4,16,64,256,65536])
    args=a,n,p,random.randrange(2),k,q,r,random.randrange(2)
    g=get(*args);m=metric(g)
    if m<best[0]:best=m,args
    if m<0:
        print("candidate",args,g,flush=True)
        import sympy as sp
        x=sp.Symbol("x");pol=sp.Poly.from_list(g[::-1],x)
        if pol.count_roots(-sp.oo,0)<pol.degree():break
    if time.monotonic()-start>235:break
print("best",best,it)
``` 

