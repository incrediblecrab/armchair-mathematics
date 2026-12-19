```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from fractions import Fraction
from random import Random
import sympy as sp

seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
factors=((2,5),(5,8),(2,8),(2,4),(5,7),(1,8))
def crosses(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
assert not any(crosses(e,f) for e,f in combinations(factors,2))

@lru_cache(maxsize=20000)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def base_count(R,h):
    # After deleting marked zeros, z_i=d_(i+1)+t_(i+1).
    # Vandermonde sums over t_2 without enumerating length tables.
    d=[R[i-1]-h[i] for i in range(3)]
    ans=0
    for t1 in range(max(0,-d[1]),min(R[1],R[0]-d[1],R[1]-d[2])+1):
        z0=d[1]+t1
        b=C(R[0],z0)*C(R[1],t1)
        for t0 in range(max(0,-d[0]),min(R[0]-z0,R[2]-d[0])+1):
            z2=d[0]+t0
            ans+=b*C(R[0]-z0,t0)*C(R[2],z2)*C(R[1]-t1+R[2]-z2,R[1]-t1-d[2])
    return ans

def outer(p,A,h,j):
    m=p[3:]; N=tuple(a+b for a,b in zip(p,m))
    arr=[]
    for q in range(N[j-1]+N[j]+1):
        hh=list(h);hh[j]=q
        E=[N[i]+hh[i-1]-hh[(i+1)%3] for i in range(3)]
        z=[A[(i+1)%3]-E[(i+1)%3] for i in range(3)]
        if any(not 0<=k<=v for k,v in zip(z,m)):
            arr.append(0);continue
        R=[n-k for n,k in zip(N,z)]
        ways=C(m[0],z[0])*C(m[1],z[1])*C(m[2],z[2])
        arr.append(ways*base_count(R,hh))
    return arr

V=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def diagonal(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return V[seed.index(e)]
    k,l=next(f for f in seed if crosses(e,f))
    def P(s,t):return diagonal(tuple(sorted((s,t))))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))

@lru_cache(None)
def numerator(e):
    n,d=sp.fraction(diagonal(e))
    assert d==sp.prod(v for v,f in zip(V,seed) if crosses(e,f))
    return [(u,int(c)) for u,c in sp.Poly(n,*V).terms()]

B=64; U=[B**i for i in range(6)]
def direct(p):
    assert 2*sum(p)+2<B
    d={0:1}
    for e,m in zip(factors,p):
        terms=[(sum(a*b for a,b in zip(u,U)),v) for u,v in numerator(e)]
        for _ in range(m):
            f=defaultdict(int)
            for u,v in d.items():
                for x,y in terms:f[u+x]+=v*y
            d=f
    return d

rng=Random(913009); stats=Counter(); best=None; nrex=None
T=sp.Symbol("T")
@lru_cache(maxsize=5000)
def rr(f):
    if len(f)<=2:return True
    if len(f)==3:return f[1]**2>=4*f[0]*f[2]
    P=sp.Poly.from_list(list(reversed(f)),gens=T)
    return sum(m*Q.count_roots(-sp.oo,0) for Q,m in P.sqf_list()[1])==P.degree()

def analyze(p,A,h,j,row,label):
    global best,nrex
    den=tuple(sum(m for e,m in zip(factors,p) if crosses(e,f)) for f in seed)
    ix=[i for i,c in enumerate(row) if c]
    if not ix:return
    stats[label,"rows"]+=1
    s,t=ix[0],ix[-1]
    if t-s<2:return
    g=gcd(*row[s:t+1])
    primitive=tuple(v//g for v in row[s:t+1])
    if not rr(primitive):
        stats[label,"nonreal"]+=1
        if nrex is None:nrex=(p,A,h,j,s,primitive)
    stats[label,"nontrivial rows"]+=1
    for q in range(s+1,t):
        L,M,R=row[q-1:q+2]
        if not L*R:continue
        stats[label,"positive-endpoint triples"]+=1
        z=M*M;w=L*R
        if best is None or z*best[1]<w*best[0]:
            hh=list(h);hh[j]=q
            ctr=tuple(a-b for a,b in zip((*A,*hh),den))
            best=(z,w,p,j+3,ctr,(L,M,R))
        if z<w:
            print("VIOLATION seed,factors,powers,direction,center,triple",seed,factors,*best[2:],flush=True)
            raise SystemExit
        if z*(q-s)*(t-q)<w*(q-s+1)*(t-q+1):
            stats[label,"Newton failures"]+=1

for p in [(2,1,1,3,2,2),(0,2,1,5,3,2),(3,2,2,3,3,3)]:
    P=direct(p)
    for j in range(3):
        roots={k-(k//U[j+3]%B)*U[j+3] for k in P}
        for root in roots:
            a=tuple(root//x%B for x in U);A,h=a[:3],a[3:]
            row=outer(p,A,h,j)
            assert all(P.get(root+i*U[j+3],0)==v for i,v in enumerate(row))
            analyze(p,A,h,j,row,"complete")
    print("Every outer row independently matched Ptolemy at powers",p,flush=True)

for p in [(0,0,0,17,14,19),(11,3,7,2,19,9),(2,2,2,28,28,28),
          (13,17,11,13,17,11),(3,7,2,39,23,31),(0,0,0,43,41,37)]:
    N=[a+b for a,b in zip(p,p[3:])]
    for trial in range(150):
        zs=[];ts=[];marked=[]
        for i in range(3):
            m=p[i+3];u=rng.randrange(m+1);v=rng.randrange(p[i]+1)
            z=u+v
            if trial%4==0:z=N[i]//2;u=min(m,z);z=u+min(p[i],z-u)
            t=rng.randrange(N[i]-z+1)
            k=(rng.randrange(u+1) if trial%3==0 else
               max(0,u-rng.randrange(4)) if trial%3==1 else min(u,rng.randrange(4)))
            zs.append(z);ts.append(t);marked.append(k)
        h=tuple(N[i-1]-zs[i-1]+ts[i] for i in range(3))
        A=tuple(N[i]+h[i-1]-h[(i+1)%3]+marked[i-1] for i in range(3))
        for j in range(3):
            row=outer(p,A,h,j)
            assert row[h[j]]>0
            analyze(p,A,h,j,row,"large")
print("Counts",dict(stats))
print("Minimum M^2/LR",Fraction(*best[:2]),"powers,direction,center,triple",best[2:])
print("First exact obstruction to outer real-rootedness (not a log-concavity failure):",nrex)
```
