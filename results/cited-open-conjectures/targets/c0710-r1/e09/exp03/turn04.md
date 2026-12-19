```python
from itertools import combinations
from functools import lru_cache
from math import gcd
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc

@lru_cache(None)
def primes(n):
    n=abs(n); out=[]; p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
        p=3 if p==2 else p+2
    return tuple(out+([n] if n>1 else []))

@lru_cache(None)
def residues(p,m):
    return ({t*t%m for t in range(m)}, {t*t%m for t in range(0,m,p)})

def local(d,a,b,p,m):
    # Primitive (U,V) has V a unit, or U a unit and p|V.
    S,T=residues(p,m)
    d,a,b=d%m,a%m,b%m
    return (any(((d*z+a)*z+b)%m in S for z in S)
            or any(((b*z+a)*z+d)%m in S for z in T))

def image_bound(a,b):
    # y^2=x(x^2+a*x+b): every descent class has signed squarefree
    # representative d|b and N^2=d*U^4+a*U^2*V^2+(b/d)*V^4.
    ds=[1]
    for p in primes(b):
        ds += [p*s for s in ds]
    ps=sorted({2,*primes(b),*primes(a*a-4*b)})
    mods=[(p,256 if p==2 else 81 if p==3 else 125 if p==5 else p*p) for p in ps]
    return sum(1 for t in ds for d in (t,-t)
               if not(d<0 and b//d<0 and a<=0)
               and all(local(d,a,b//d,p,m) for p,m in mods))

def cert(u,v):
    # Four hits at 0,u,v,u+v yield on E: y²=z(z+u²)(z+v²)
    # a point of abscissa z=uv+uv(u+v)*t, with t>0.
    e=(0,-u*u,-v*v)
    delta=u*v*(u*u-v*v)
    tors=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if delta%p==0: continue
        S=residues(p,p)[0]
        n=1
        for z in range(p):
            k=z*(z+u*u)*(z+v*v)%p
            n+=1 if k==0 else 2 if k in S else 0
        tors=gcd(tors,n)
        if tors==8: break
    if tors!=8: return False
    # The eight known points have z in {0,-u²,-v²,uv,-uv} or are infinity.
    for j in range(3):
        h=e[j]-e[(j+1)%3]; k=e[j]-e[(j+2)%3]
        a=h+k; b=h*k
        n=image_bound(a,b)
        if n>4: continue
        m=image_bound(-2*a,a*a-4*b)
        assert n*m>=4
        if n*m<8: return True  # 2^rank = |im(alpha)|*|im(alpha')|/4
    return False

F={(u,v) for v in range(2,69) for u in range(1,min(v,70-v))
   if gcd(u,v)==1 and cert(u,v)}
print("independent rank-zero, torsion-order-eight symmetric shapes:",len(F),flush=True)

def clauses_for(I):
    pool=set(I)
    for i,j,k in combinations(I,3):
        u,v=j-i,k-i
        if j+v not in pool: continue
        g=gcd(u,v)
        if (u//g,v//g) in F:
            yield [-(t+1) for t in (i,j,k,j+v)]

def test(c,r):
    D=list(range(c,70,25))
    L=[list(range((c+s*r)%5,70,5)) for s in (-1,1)]
    I=sorted(D+L[0]+L[1])
    C=CardEnc.atleast([i+1 for i in I],14,top_id=70)
    top=C.nv
    with Solver(name="g3",bootstrap_with=C.clauses) as so:
        for cl in clauses_for(I): so.add_clause(cl)
        if not so.solve(): return 0
        for lane in L:
            cs=CardEnc.atmost([i+1 for i in lane],6,top_id=top)
            top=cs.nv
            for cl in cs.clauses: so.add_clause(cl)
        if not so.solve(): return 1
        for lane in L:
            for K in combinations(lane,6):
                if K[-1]-K[0]<=55: so.add_clause([-(i+1) for i in K])
        if not so.solve(): return 2
        return 3

res={(c,r):test(c,r) for c in range(25) for r in (1,2)}
print("cases first UNSAT: symmetric quartets alone / plus Q(14) / plus Q(12) / unresolved",
      [sum(z==s for z in res.values()) for s in range(4)])
print("unresolved cases",[k for k,z in res.items() if z==3])
print("certified normalized shapes",sorted(F))
```
