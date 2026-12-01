```python
# Full-fiber lifts followed by principal truncations of the vertical flat.
# This lets one change the flag counts at an interior rank rather than
# truncating the whole geometry.  For depth one the input base is over GF(q).
import math,random,time
from functools import lru_cache
import numpy as np
import sympy as sp
C=math.comb
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

def lift(P,n,k,q):
    ulist=list(range(k))+[n]
    return [(P[i][0]+min(k,u),
             {j*(k+1)+vpos:c*Q(u,v,q)*q**((u-v)*P[j][0])
              for j,c in row.items() for vpos,v in enumerate(ulist) if v<=u})
            for i,(r,row) in enumerate(P) for u in ulist]
def pg(n,k,q):
    dims=list(range(k))+[n]
    return [(min(u,k),{j:Q(u,v,q) for j,v in enumerate(dims) if v<=u}) for u in dims]
def uniform(n,k):
    return [(u,{v:C(n if u==k else u,v) if v<u else 1 for v in range(u+1)}) for u in range(k+1)]
def trunc(P,r):
    ids=[i for i,(a,z) in enumerate(P) if a<r or i==len(P)-1];ix={j:i for i,j in enumerate(ids)}
    return [(min(r,P[i][0]),{ix[j]:v for j,v in P[i][1].items() if j in ix}) for i in ids]
def chow(P):
    U=[];H=[]
    for b,(r,z) in enumerate(P):
        mu={}
        for t,v in z.items():
            if t!=b:
                for s,c in U[t].items():mu[s]=mu.get(s,0)-v*c
        mu[b]=1;U.append(mu)
        h=[0]*max(1,r);h[0]=abs(mu.get(0,0))
        for s,c in mu.items():
            d=r-P[s][0]
            if d<2 or not c:continue
            for j,u in enumerate(H[s]):
                t=abs(c)*u
                for l in range(1,d): h[j+l]+=t
        H.append(h)
    h=H[-1];assert h==h[::-1]
    g=[];d=len(h)-1
    for i in range(d//2+1):
        g.append(h[i]-sum(c*C(d-2*j,i-j) for j,c in enumerate(g)))
    return h,g
def test(P,tag):
    h,g=chow(P);d=len(g)-1;a=math.log(g[0]); sl=(math.log(g[-1])-a)/d
    u=[math.log(c)-a-j*sl for j,c in enumerate(g)]
    roots=np.roots([math.exp(max(-730,y-max(u))) for y in u[::-1]])
    if max(abs(x.imag)/max(abs(x),1.e-300) for x in roots)>1.e-7:
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
        cert=[(v.degree(),v.count_roots(-sp.oo,0),e) for v,e in p.sqf_list()[1]]
        if any(de!=nr for de,nr,e in cert):
            print("EXACT HIT",tag,h,g,cert,flush=True);raise SystemExit
        return 0
    u=sorted(math.log(max(abs(x),1e-300)) for x in roots)
    return min(y-x for x,y in zip(u,u[1:]))
rng=random.Random(874249); start=time.monotonic();best={};checked=0
for it in range(15000):
    a=rng.randrange(2,12);k=rng.randrange(1,11)
    u=rng.choice([1,2,3,7,17,32])
    n=k+rng.choice([0,1,2,3,7,19])
    v=u*rng.choice([1,2,3,6])
    # PG(a-1,2^u) embeds over GF(2^v); uniforms use the rational normal curve.
    if rng.randrange(3):
        q=2**u;P=pg(a,a,q);tag=[("PG",a,u)]
    else:
        z=rng.randrange(a,a+2**min(10,u)+1)
        if z>2**v+1 and z!=a:continue
        P=uniform(z,a);tag=[("U",a,z)]
    P=lift(P,n,k,2**v);tag.append(("lift-contract",n,k,v))
    if rng.randrange(3)==0:
        t=rng.randint(5,max(5,a+k));P=trunc(P,t);tag.append(("tr",t))
    if P[-1][0]<5:continue
    s=test(P,tag);checked+=1;r=P[-1][0]
    if r not in best or s<best[r][0]:best[r]=(s,tag)
    if time.monotonic()-start>160:break
print("principal vertical truncation tests:",checked)
for r in sorted(best):print(r,best[r])
```
