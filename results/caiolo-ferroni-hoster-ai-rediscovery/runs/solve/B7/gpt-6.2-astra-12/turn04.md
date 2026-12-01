```python
# Self-contained: the preceding import failure means files do not persist between runs.
from math import comb, prod, log, exp
from functools import lru_cache
import random, time
import numpy as np
import sympy as sp

@lru_cache(None)
def qb(n,k,q):
    if k==0 or k==n: return 1
    return qb(n-1,k-1,q)+q**k*qb(n-1,k,q)

def geom(kind,r,q):
    Z=[]
    for i in range(r+1):
        if kind=="PG": a=[qb(i,j,q) for j in range(i+1)]
        elif kind=="AG": a=[1]+[q**(i-j)*qb(i-1,j-1,q) for j in range(1,i+1)]
        else: a=[comb(q if i==r else i,j) for j in range(i)]+[1]
        Z.append(a)
    return Z

# F*_s/(1+x)^rank(s) is a polynomial in t=x/(1+x)^2.
# Q_d=(1+...+x^d)/(1+x)^d satisfies Q_d=Q_{d-1}-t Q_{d-2}.
# Encode a gamma polynomial by its value at base B > total maximal chains:
# Thm 4.9 bounds the sum of its nonnegative coefficients by this count.
def family(A,C):
    a,b=len(A)-1,len(C)-1
    N=a+b
    flags=comb(N,a)*prod(z[-2] for z in A[1:]+C[1:])
    bits=flags.bit_length()+1
    B=1<<bits
    Q=[1,1]
    for i in range(2,N+1): Q.append(Q[-1]-B*Q[-2])
    F={}; W=[0]*(N+1)
    for i in range(a+1):
        for j in range(b+1):
            n=i+j
            V=[0]*n
            for k,ak in enumerate(A[i]):
                for l,cl in enumerate(C[j]):
                    if k+l<n: V[k+l]+=ak*cl*F[k,l]
            F[i,j]=sum((-1 if (n-k)%2==0 else 1)*Q[n-k]*v for k,v in enumerate(V)) if n else 1
            W[n]+=A[a][i]*C[b][j]*F[i,j]
    for r in range(5,N+1):
        z=sum((-1 if (r-k)%2==0 else 1)*Q[r-k-1]*W[k] for k in range(r))
        g=[]
        for _ in range((r-1)//2+1):
            g.append(z&(B-1))
            z>>=bits
        assert z==0 and 0<sum(g)<=flags
        yield r,g

def exact_sign_at(g,z):
    n,d=float(z).as_integer_ratio()
    p=g[-1]; h=1
    for v in reversed(g[:-1]):
        h*=d; p=n*p+h*v
    return (p>0)-(p<0)

def certify(g):
    while g[-1]==0: g=g[:-1]
    d=len(g)-1
    if not d: return True,1.
    scale=exp((log(g[0])-log(g[-1]))/d)
    roots=np.roots([exp(log(c)-log(g[0])+i*log(scale)) if c else 0 for i,c in reversed(list(enumerate(g)))])
    rs=sorted(z.real*scale for z in roots)
    sep=min(((v-u)/abs(u) for u,v in zip(rs,rs[1:]) if u),default=1.)
    # One sign change per disjoint interval certifies *all* roots, without
    # taking any floating-point value as evidence about polynomial signs.
    if all(exact_sign_at(g,(u+v)/2)==(-1)**(d-i-1) for i,(u,v) in enumerate(zip(rs,rs[1:]))) and rs[-1]<0:
        return True,sep
    p=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
    return sum(m for _,m in p.intervals())==d,sep

assert dict(family(geom("U",4,4),geom("U",1,1)))[5]==[1,22,16]
rng=random.Random(741293)
def sample(r):
    k=rng.choice(["U","PG","AG"])
    q=rng.choice([r,r+1,2*r,10*r,1000,10**6]) if k=="U" else rng.choice([2,3,7,31,257,1009])
    return k,r,q

start=time.monotonic(); pairs=0; certified=0; seen=set(); best=(2,None)
while pairs<3000 and time.monotonic()-start<130:
    p=sample(rng.randint(2,13)); q=sample(rng.randint(1,11))
    key=tuple(sorted((p,q)))
    if key in seen: continue
    seen.add(key); pairs+=1
    for r,g in family(geom(*p),geom(*q)):
        ok,sep=certify(g)
        if not ok:
            print("COUNTEREXAMPLE: rank",r,"truncation of direct sum",p,q,"gamma",g,flush=True)
            raise SystemExit
        certified+=1
        if sep<best[0]: best=sep,(p,q,r)
print("Direct sums and truncations:",pairs,"factor pairs;",certified,"polynomials certified real-rooted. Closest relative root spacing:",best)
```
