```python
from functools import cache
from math import comb, log
from collections import Counter
import sympy as sp, numpy as np, random, time

@cache
def G(n,k,q):
    if k<0 or k>n: return 0
    return 1 if k in (0,n) else G(n-1,k-1,q)+q**k*G(n-1,k,q)

# PG(j-1,q) and PG(v-1,Q), the latter containing the Q-span
# of a rational e-flat in the former; possibly truncate their union.
@cache
def noextra(v,e,b,q,Q):
    return sum((-1)**l*q**comb(l,2)*G(e,l,q)*G(v-l,b-l,Q) for l in range(min(e,b)+1))
def norm(j,v,e):
    if j==e: return (0,v,0)
    if v==0: return (j,0,0)
    if v==1 and e==1: return (j,0,0)
    return (j,v,e)
def rank(t): return t[0]+t[1]-t[2]
def run(j,v,e,q,Q,rs):
    @cache
    def down(t):
        j,v,e=t
        out=Counter()
        for c in range(e+1):
            for d in range(j-e+1):
                n=G(e,c,q)*G(j-e,d,q)*q**((e-c)*d)
                for b in range(c,v+1):
                    w=n*noextra(v-c,e-c,b-c,q,Q)
                    if w: out[norm(c+d,b,c)]+=w
        assert out[t]==1
        return out
    @cache
    def F(t):
        r=rank(t)
        if not r: return (1,)
        a=[0]*(r+1)
        for u,w in down(t).items():
            d=r-rank(u)
            if not d: continue
            n=(-1)**(1+d)*w
            for i,y in enumerate(F(u)):
                h=n*y
                for k in range(i,i+d+1): a[k]+=h
        return tuple(a)
    t=norm(j,v,e)
    for r in rs:
        a=[0]*r
        for u,w in down(t).items():
            d=r-rank(u)
            if d<=0: continue
            n=w*(-1)**(1+d)
            for i,y in enumerate(F(u)):
                h=n*y
                for k in range(i,i+d): a[k]+=h
        assert a==a[::-1]
        yield r,a
x=sp.Symbol("x")
def chk(h):
    p=list(h); d=len(p)-1; g=[]
    for i in range(1+d//2):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    l=np.array([log(a) for a in g]); n=len(g)-1
    z=np.roots(np.exp(l-l[0]+np.arange(n+1)*(l[0]-l[-1])/n)[::-1])
    if max(abs(u.imag/u) for u in z)>1e-5:
        B=sp.Poly.from_list(g[::-1],x).sqf_part()
        if B.count_roots(-sp.oo,0)<B.degree(): return -1
    zz=sorted(map(abs,z));return min(b/a-1 for a,b in zip(zz,zz[1:]))
best=(100,None); random.seed(644); ct=0; start=time.monotonic()
while time.monotonic()-start<225:
    q=random.choice([2,3,7,31,101])
    Q=q**random.choice([2,3,5,9])
    j=random.randrange(3,14);v=random.randrange(2,12);e=random.randint(1,min(j-1,v))
    R=j+v-e
    for r,h in run(j,v,e,q,Q,range(max(5,R-6),R+1)):
        m=chk(h);ct+=1
        if m<0: print('FOUND',j,v,e,q,Q,r,h);raise SystemExit
        if m<best[0]: best=(m,(j,v,e,q,Q,r))
print(ct,best)
```
