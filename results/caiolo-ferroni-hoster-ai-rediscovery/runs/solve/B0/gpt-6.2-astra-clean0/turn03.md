```python
from math import comb, prod, log, exp
from itertools import product
from functools import lru_cache
import random, numpy as np
rng=random.Random(137)
@lru_cache(None)
def C(n,k,q):
    if q==1:return comb(n,k)
    return prod(q**j-1 for j in range(n-k+1,n+1))//prod(q**j-1 for j in range(1,k+1))
def geom(r,q=1):
    return [(j,{k:C(j,k,q) for k in range(j+1)}) for j in range(r+1)]
def trunc(P,r):
    if P[-1][0]==r:return P
    ids=[j for j,(d,z) in enumerate(P) if d<r]+[len(P)-1]
    ix={i:j for j,i in enumerate(ids)}
    return [(min(r,P[i][0]),{ix[k]:v for k,v in P[i][1].items() if k in ix}) for i in ids]
def direct(P,Q,r):
    ids=[(i,j) for i,(a,_) in enumerate(P) for j,(b,_) in enumerate(Q) if a+b<r]+[(len(P)-1,len(Q)-1)]
    ix={k:i for i,k in enumerate(ids)}
    return [(min(r,P[i][0]+Q[j][0]),{ix[k,l]:u*v for k,u in P[i][1].items() for l,v in Q[j][1].items() if (k,l) in ix}) for i,j in ids]
def layers(dims,q,mask):
    ids=[js for js in product(*(range(d+1) for d in dims)) if not any(js) or mask[max(i for i,v in enumerate(js) if v)]]
    ix={js:i for i,js in enumerate(ids)}
    def cnt(js,ks):
        s=0;z=1
        for j,k in zip(js,ks):
            z*=C(j,k,q)*q**(s*k);s+=j-k
        return z
    return [(sum(js),{ix[ks]:cnt(js,ks) for ks in product(*(range(j+1) for j in js)) if ks in ix}) for js in ids]
def chow(P):
    F=[]
    for i,(a,row) in enumerate(P):
        if not i:F.append([1]);continue
        f=[0]*(a+2)
        for k,m in row.items():
            if k==i:continue
            d=a-P[k][0];v=m if d%2 else -m
            for j,c in enumerate(F[k]):
                b=v*c; f[j]+=b; f[j+d+1]-=b
        for j in range(1,a+1):f[j]+=f[j-1]
        F.append(f[:a+1])
    h=F[-1].copy()
    a=P[-1][0]
    for k,m in P[-1][1].items():
        if k==len(P)-1:continue
        d=a-P[k][0];v=-m if d%2 else m
        for j,c in enumerate(F[k]):h[d+j]+=v*c
    assert h.pop()==0 and h==h[::-1]
    return h
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def check(P,name):
    h=chow(P);g=gamma(h)
    while g and not g[-1]:g.pop()
    if len(g)<3:return
    assert min(g)>0,(name,g)
    d=len(g)-1;l=(log(g[0])-log(g[-1]))/d
    rt=np.roots([exp(log(v)+i*l-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(rt.imag)/(1e-100+abs(rt.real)))>1e-5:
        print("candidate",name,h,g,flush=True)
        import sympy as sp
        t=sp.symbols('t');f=sp.Poly.from_list(g[::-1],t)
        if sum(m for _,m in f.intervals())<d:raise SystemExit("EXACT HIT")
print('check U34',chow(trunc(geom(4),3)),flush=True)
for _ in range(450):
    r=rng.randint(5,12);q=rng.choice([2,3,7,23,257])
    d=rng.randint(1,r-1)
    A=layers((d,r-d),q,(False,True))
    j=rng.randint(5,r)
    check(trunc(A,j),('layer',r,d,q,j))
    u=rng.choice([1,2,4,8]);n=rng.choice([u,u+3,u+10])
    b=trunc(geom(n),u)
    k=rng.randint(5,min(14,r+u))
    check(direct(A,b,k),('layer+U',r,d,q,u,n,k))
for _ in range(700):
    a,b=rng.randint(2,10),rng.randint(2,10)
    r=rng.randint(5,a+b) if a+b>=5 else a+b
    i,j=rng.randint(a,a+5),rng.randint(b,b+5)
    p,q=rng.choice([1,2,7,257]),rng.choice([1,2,5,101])
    P=direct(trunc(geom(i,p),a),trunc(geom(j,q),b),r)
    check(P,('pair',i,a,p,j,b,q,r))
print('No hits in both batches.')
```
