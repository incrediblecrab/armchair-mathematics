```python
from math import comb,log
from functools import lru_cache
import random,time,numpy as np
rng=random.Random(4792)
@lru_cache(None)
def Q(n,k,q):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
# Row i lists every superflat type with its multiplicity.
def basic(r,q,what):
    z=[]
    for i in range(r+1):
        row={}
        for j in range(i,r+1):
            if what=='B':v=comb(r-i,j-i)
            if what=='P' or what=='A' and i:v=Q(r-i,j-i,q)
            if what=='A' and not i:v=q**(r-j)*Q(r-1,j-1,q) if j else 1
            if type(what)==int:v=comb(what-i,j-i) if j<r else 1
            row[j]=v
        z.append(row)
    return list(range(r+1)),z
def tr(m,r):
    a,z=m
    if r==a[-1]:return m
    ids=[i for i in range(len(a)-1) if a[i]<r]+[len(a)-1];d={i:k for k,i in enumerate(ids)}
    return [a[i] for i in ids[:-1]]+[r],[{d[k]:v for k,v in z[i].items() if k in d} for i in ids]
def lift(N,M,q,r):
    u,f=N; v,g=M;a=u[-1];b=v[-1]
    ids=[(-1,k) for k in range(len(u)) if u[k]<r]+[(i,k) for k in range(1,len(v)) for i in range(a+1) if v[k]+i<r]+[(a,len(v)-1)]
    idx={s:j for j,s in enumerate(ids)}
    ranks=[(u[k] if i<0 else i+v[k]) for i,k in ids[:-1]]+[r];z=[]
    for j,(i,k) in enumerate(ids):
        row={}
        if i<0:
            row={idx[-1,l]:w for l,w in f[k].items() if (-1,l) in idx}
            d0,t0=u[k],0
        else:d0,t0=i,k
        for t,w in g[t0].items():
            if t==0:continue
            for d in range(d0,a+1):
                if (d,t) not in idx:continue
                row[idx[d,t]]=Q(a-d0,d-d0,q)*w*q**((a-d)*(v[t]-v[t0]))
        z.append(row)
    return ranks,z
def gamma(m):
    a,z=m;r=a[-1];n=len(a);ch=[0]*n;ch[-1]=1
    for j in reversed(range(n-1)):ch[j]=sum(w*ch[k] for k,w in z[j].items() if a[k]==a[j]+1)
    b=ch[0].bit_length()+r+2;mask=(1<<b)-1
    w=[(-1)**(1+i)*sum(1<<(b*k) for k in range(i+1)) for i in range(r+1)]
    f=[0]*n;f[-1]=1
    for j in reversed(range(n-1)):
        f[j]=((-1)**(r-a[j])<<(b*(r-a[j])))+sum(v*f[k]*w[a[k]-a[j]] for k,v in z[j].items() if k!=j)
    h=[(f[0]>>(i*b))&mask for i in range(r)]
    o=h.copy();g=[]
    for j in range((r-1)//2+1):
        g.append(h[j])
        for k in range(r-2*j):h[j+k]-=g[-1]*comb(r-1-2*j,k)
    assert not any(h)
    return g,o
def score(g):
    lg=[log(v) for v in g];sl=(lg[0]-lg[-1])/(len(g)-1)
    roots=sorted(np.roots(np.exp(np.array([v-lg[0]+i*sl for i,v in enumerate(lg)][::-1]))),key=lambda t:t.real)
    if any(abs(v.imag)>1e-8*abs(v.real) for v in roots):
        import sympy as sp
        f=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
        if f.count_roots(-sp.oo,0)!=f.degree():return -1
    return min(log(abs(x/y)) for x,y in zip(roots,roots[1:]))
best={};t0=time.time();trials=0
while time.time()-t0<200:
    def mk():
        r=rng.randint(1,7);q=rng.choice([2,4,8,16,256,2**16]);s=rng.choice(['P','A','B',rng.choice([r+1,2*r,1001])])
        return basic(r,q,s),(r,q,s)
    m,desc=mk()
    for _ in range(rng.randrange(1,5)):
        l,ld=mk()
        q=rng.choice([2,4,8,16,256,2**16,2**24]);R=m[0][-1]+l[0][-1]
        r=rng.randint(min(R,4),min(R,13))
        if rng.randrange(2):m,l=l,m;desc,ld=ld,desc
        m=lift(m,l,q,r);desc=(desc,ld,q,r)
        if len(m[0])>170:break
    if r<5:continue
    g,h=gamma(m);s=score(g);trials+=1
    if r not in best or s<best[r][0]:best[r]=(round(s,6),desc)
    if s<0:print("CANDIDATE",desc,g,h,flush=True);break
print(trials)
for r in sorted(best):print(r,best[r])
```
