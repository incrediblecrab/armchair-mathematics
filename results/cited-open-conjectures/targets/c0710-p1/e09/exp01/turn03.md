```python
from itertools import combinations, product
from math import gcd, prod
from sympy import factorint, primerange

def sf(n):
    return (1 if n > 0 else -1)*prod(int(p) for p,e in factorint(abs(n)).items() if e%2)

cases = [(0,1,3,51,52,54), (0,1,2,51,53,54)]
for I in cases:
    print("I =", I)
    for b,c in combinations(I,2):
        fields = {}
        for d in I:
            if d not in (b,c):
                fields.setdefault(sf((d-c)*(d-b)), []).append(d)
        if 1 in fields or any(len(ds)>1 for ds in fields.values()):
            print("  root-ratio anchors",(b,c),"splitting squareclasses",fields)

# For the first unresolved class set u/v=root(51)/root(3), gcd(u,v)=1.
# At 0,54 the binary forms 17v^2-u^2 and 17u^2-v^2 must be squares.
# At 1,52 the products L1*L2 and L3*L4 must be 6 and 3 times
# squares, respectively. All four L's are positive for either orientation.
def lines(u,v):
    return (5*v-u,5*v+u,7*u-v,7*u+v)

def quadratics(u,v):
    return (17*v*v-u*u,17*u*u-v*v)

def divisors_sf(n):
    return sorted(prod(s) for i in range(len(factorint(n))+1)
                  for s in combinations(factorint(n),i))

twists = {(a,sf(6*a),b,sf(3*b))
          for a,b in product(divisors_sf(30),divisors_sf(42))}
print("64 starting squareclass patterns:",len(twists))

def keep_local(twists,p,e):
    m = p**e
    sq = {x*x % m for x in range(m)}
    unitreps = [1,3,5,7] if p==2 else [1,next(x for x in range(2,p) if pow(x,(p-1)//2,p)==p-1)]
    possible = {d:{(d*z) % m for z in sq} for T in twists for d in T}
    charts = [(x,1) for x in range(m)]+[(1,x) for x in range(0,m,p)]
    vectors = set()
    for u,v in charts:
        if all(z%m in sq for z in quadratics(u,v)):
            L = lines(u,v)
            for h in unitreps:
                vectors.add(tuple(h*x%m for x in L))
    return {T for T in twists if any(all(z in possible[d] for z,d in zip(V,T)) for V in vectors)}

for p,e in [(2,9),(3,5),(5,3),(7,3),(13,2),(17,2),(53,2)]+[(int(p),1) for p in primerange(11,110) if p not in (13,17,53)]:
    old = len(twists)
    twists = keep_local(twists,p,e)
    if old!=len(twists):
        print("  modulo",p**e,":",old,"->",len(twists))
print("locally surviving twists:",sorted(twists))
print("constant-slope twist:",tuple(map(sf,lines(1,1))))
```
