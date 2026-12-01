```python
# Full-fiber lifts: over GF(q), lift every old projective point to all
# points above it under projection with k-dimensional kernel. Include
# either all or none of the projective points in the kernel. A flat
# over a rank-j base flat with u-dimensional vertical part has rank j+u.
import math, random, time
from functools import lru_cache
import numpy as np
import sympy as sp

@lru_cache(None)
def Q(n,k,q):
    return 1 if k==0 or k==n else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

def lift(P,k,q,vertical):
    ty=[(i,u) for i in range(len(P)) for u in range(k+1)
        if i or u==0 or vertical]
    ix={t:j for j,t in enumerate(ty)}
    return [(P[i][0]+u,{ix[j,v]:m*Q(u,v,q)*q**((u-v)*P[j][0])
                          for j,m in P[i][1].items() for v in range(u+1)
                          if (j,v) in ix}) for i,u in ty]

def trunc(P,r):
    ty=[i for i,(j,row) in enumerate(P) if j<r or i==len(P)-1]
    ix={t:j for j,t in enumerate(ty)}
    return [(min(r,P[i][0]),{ix[j]:m for j,m in P[i][1].items() if j in ix}) for i in ty]

def chow(P):
    U=[];H=[]
    for b,(r,z) in enumerate(P):
        mu={}
        for t,n in z.items():
            if t!=b:
                for s,c in U[t].items(): mu[s]=mu.get(s,0)-n*c
        mu[b]=1;U.append(mu)
        h=[0]*max(1,r);h[0]=abs(mu.get(0,0))
        for s,c in mu.items():
            d=r-P[s][0]
            if d<2 or not c:continue
            for j,u in enumerate(H[s]):
                t=abs(c)*u
                for l in range(1,d): h[j+l]+=t
        H.append(h)
    h=H[-1]; assert h==h[::-1]
    g=[];d=len(h)-1
    for i in range(d//2+1):
        g.append(h[i]-sum(c*math.comb(d-2*j,i-j) for j,c in enumerate(g)))
    return h,g

def test(P,tag):
    h,g=chow(P)
    d=len(g)-1; a=math.log(g[0]); sl=(math.log(g[-1])-a)/d
    u=[math.log(c)-a-j*sl for j,c in enumerate(g)]
    rt=np.roots([math.exp(max(-730,y-max(u))) for y in u[::-1]])
    if any(v==0 for v in rt):return 100
    if max(abs(x.imag)/abs(x) for x in rt)>1.e-7:
        x=sp.Symbol("x");f=sp.Poly.from_list(g[::-1],x)
        cert=[(p.degree(),p.count_roots(-sp.oo,0),e) for p,e in f.sqf_list()[1]]
        if any(de!=nr for de,nr,e in cert):
            print("EXACT HIT",tag,h,g,cert,flush=True);raise SystemExit
        return 0
    u=sorted(math.log(abs(x)) for x in rt)
    return min(y-x for x,y in zip(u,u[1:]))

def standard(m,n):
    return [(i,{j:math.comb(i if i<m else n,j) if j<i else 1 for j in range(i+1)}) for i in range(m+1)]
assert chow(lift(standard(3,3),2,2,True))[0][0]==2**(3*2+1)
rng=random.Random(8781); start=time.monotonic(); best={}; checked=0
for it in range(5000):
    m=rng.randint(1,7); n=rng.choice([m,m+1,2*m,50*m]); e=max(1,(n-1).bit_length())
    P=standard(m,n); tag=[("U",m,n)]
    for s in range(rng.randint(1,4)):
        k=rng.randrange(1,6)
        if (k+1)*len(P)>550: break
        e*=rng.choice([1,1,1,2,3])
        if e>70: break
        v=rng.randrange(2);P=lift(P,k,2**e,v);tag.append(("lift",k,e,v))
    if P[-1][0]<5: continue
    if rng.randrange(3)==0:
        t=rng.randint(5,P[-1][0]);P=trunc(P,t);tag.append(("tr",t))
    s=test(P,tag);checked+=1;r=P[-1][0]
    if r not in best or s<best[r][0]:best[r]=(s,tag)
    if time.monotonic()-start>160:break
print("distinctive full-fiber lift trials:",checked)
for r in sorted(best):print(r,best[r])
```
