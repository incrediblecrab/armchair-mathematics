```python
from itertools import combinations, product
from collections import Counter
import sympy as sp

E=frozenset(range(1,8))
pair=list(map(frozenset,combinations(sorted(E),2)))
tri=sorted({frozenset((i,j,i^j)) for i,j in pair},key=sorted)
planes=tri+[E-u for u in tri]
T=frozenset((1,2,3))
flats=[frozenset()]+[frozenset((i,)) for i in sorted(E)]+pair+planes+[E]
intervals=[(A,B,[J for J in flats if A<J<B]) for A in flats for B in flats if A<B]
F=lambda s:frozenset(map(int,s))
t=sp.symbols('t',integer=True,nonnegative=True)
a=t+7
C={F(k):v for k,v in [('12',2),('14',2),('23',3+t),('24',2)]}
B={F(k):v for k,v in [('123',5+t),('145',2),('246',2),('2367',3+t),('2345',5+t),
                       ('1346',2),('1256',2),('1247',4)]}
z={J:sp.sympify(C.get(J,B.get(J,a if J==E else 0))) for J in flats}

# Enumerate nonnegative integral masses from scratch, rather than relying on
# an LP. Record an explicit witness for the seed and increment on every interval.
def comps(n,m):
    if m==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i,m-1): yield (i,)+tail
for stage in (0,1):
    zz={J:int(v.subs(t,0) if stage==0 else v.coeff(t)) for J,v in z.items()}
    wits={}
    for A,D,mid in intervals:
        atoms=sorted(D-A); budget=zz[D]-zz[A]
        for w in comps(budget,len(atoms)):
            if all(sum(x for p,x in zip(atoms,w) if p in J)>=zz[J]-zz[A] for J in mid):
                wits[A,D]=w
                break
        assert (A,D) in wits,(stage,A,D)
    print("seed" if stage==0 else "increment","certified intervals",len(wits),"empty-flag witness",wits[frozenset(),E])

# Compute signed Euler independently by successive exact sequences on the
# exceptional divisors in the characteristic-two realization of F7*.
def add(xs): return sum(xs,sp.Integer(0))
def cub(x): return sp.expand(x*(x-1)*(x-2)/6)
def quad(x): return sp.expand(x*(x-1)/2)
j=sp.symbols('j',integer=True,positive=True)
chiP3=cub(3-a)
chiPts=add(sp.summation((j-1)*(j-2)/2,(j,1,z[A])) for A in planes)
chiLines=sp.Integer(0)
V=a**3-add(z[A]**3 for A in planes)
for K in pair:
    js=[A for A in planes if K<=A]
    bk=add(z[A] for A in js); k=len(js); c=z[K]
    chiLines+=sp.summation((1-j)*(1-a+bk+(1-k)*j),(j,1,c))
    V-=3*(a-bk)*c*c+2*(k-1)*c**3
chi=sp.expand(chiP3+chiPts+chiLines)
h=z[T]
inner=[K for K in pair if K<=T]
S=[K for K in pair if not K<=T and z[K]==2]
forced={K for K in inner if any(z[A]-z[K]==2 for A in planes if A!=T and K<=A)}
slack=sp.expand(quad(h)-add(quad(z[K]) for K in inner))
mark=add(z[K] for K in forced)
ext=[sp.expand(1-h+add(z[L] for L in inner if any(K|L<=A for A in planes))) for K in S]
print("h, central slack, charge, exterior contributions",h,slack,mark,ext)
print("K-theory: chi(P3), plane-point change, line change",
      *(sp.factor(v) for v in (chiP3,chiPts,chiLines)))
print("V,Q",sp.expand(V),-chi)
assert sp.expand(slack-mark+sum(ext))==-chi==0 and sp.expand(V).coeff(t)>0

# General local consequence, used in reducing Q to a surface score. If m
# selected exterior lines see the same inner line, its marked plane has
# rank-three square <= (c+2)^2-c^2-4m; nefness forces c+1-m>=0.
c,m=sp.symbols('c m')
print("rank-three square upper bound in a forced plane",sp.factor((c+2)**2-c**2-4*m))
```
