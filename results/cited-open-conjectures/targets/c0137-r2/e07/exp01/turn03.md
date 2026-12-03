```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd, prod
import sympy as s
from sympy.polys.specialpolys import dup_zz_cyclotomic_poly

x = s.Symbol("x")

# Close the equal-totient gap in the same monic unit sextic search.
# Distinct equal-totient indices have nonunit cyclotomic resultant only
# for {n,2n}, n odd. If 2 divides Res(f,Phi_n), their reductions share
# a root of order n in F_(2^d) for some d<=6. Otherwise the ordinary
# resultant-one window applies. Thus the uniform cutoff 105 covers both.
K = 105
mirror_exceptions = sorted({int(n) for d in range(1,7)
                            for n in s.divisors(2**d-1) if n>1})
print("odd mirror indices potentially having even resultant:", mirror_exceptions)
assert max(mirror_exceptions) <= 63 < K

# Independent index enumeration: six distinct primes already cost >=180.
# For at most five, j/h <= (1/2)*prod(2p/(p-1)), maximized at 2,3,5,7,11.
first = (2,3,5,7,11,13)
assert 2*prod(F(p-1,2) for p in first) == 180
J = int(F(K,2)*prod(F(2*p,p-1) for p in first[:5]))
groups = defaultdict(list)

@lru_cache(None)
def cyclovalue(j,t):
    up,dn = [j],[]
    for p in s.factorint(j):
        up,dn = up+[d//p for d in dn],dn+[d//p for d in up]
    q,r = divmod(prod(t**d-1 for d in up),prod(t**d-1 for d in dn))
    assert r==0
    return q

for j in range(2,J+1):
    fac = s.factorint(j)
    phi = prod((p-1)*p**(v-1) for p,v in fac.items())
    if 2*phi > K*(1<<len(fac)):
        continue
    plus = next(iter(fac)) if len(fac)==1 else 1
    minus = (0 if j==2 else 1 if j%2 else plus if j%4==0 else
             max(fac) if len(fac)==2 else 1)
    groups[phi].append((j,plus,minus))

print("equal-degree window: index bound",J,"indices",sum(map(len,groups.values())),
      "distinct unordered pairs",sum(len(g)*(len(g)-1)//2 for g in groups.values()),
      flush=True)

buckets = defaultdict(list)
pairs = 0
for phi,g in groups.items():
    if phi<12:
        continue  # Both f and its distinct monic reversal must divide S.
    for (n,np,nm),(m,mp,mm) in combinations(g,2):
        test = (n,m,cyclovalue(n,11)+cyclovalue(m,11))
        for u in s.divisors(np+mp):
            for v in s.divisors(nm+mm):
                buckets[u,v].append(test)
        pairs += 1
print("pairs with room for both sextics:",pairs,flush=True)

# Rebuild the coefficient box directly from its log-simplex vertex.
r,R = F(3,5),F(25,9)
radii = (R,R,r,r,r,r)
bounds = [int(sum(prod(z) for z in combinations(radii,k))) for k in range(1,6)]
P = [0]+[int(sum(z**k for z in radii)) for k in range(1,5)]
I = [0]+[int(sum(z**(-k) for z in radii)) for k in range(1,5)]
print("Vieta bounds:",bounds,"Newton bounds:",P[1:],I[1:],flush=True)

def outside(c):
    w = [z*3**(6-i)*5**i for i,z in enumerate(c)][::-1]
    while len(w)>1:
        u,v = w[0],w[-1]
        if abs(u)<=abs(v):
            return False
        w = [u*h-v*j for h,j in zip(w[:-1],w[:0:-1])]
        g = reduce(gcd,w)
        w = [h//g for h in w]
    return True

def evaluate(c,t):
    v=0
    for z in c:
        v=v*t+z
    return v

@lru_cache(None)
def cyclo(j):
    return s.Poly.from_list(dup_zz_cyclotomic_poly(j,s.ZZ),x,domain=s.ZZ)

stats = Counter()
for a in range(-bounds[0],bounds[0]+1):
    for b in range(-bounds[1],bounds[1]+1):
        if abs(a*a-2*b)>P[2]:
            continue
        for e in range(-bounds[4],bounds[4]+1):
            for d in range(-bounds[3],bounds[3]+1):
                if abs(e*e-2*d)>I[2] or (a==e and b==d):
                    continue
                q,t = 3*a*b-a**3,3*e*d-e**3
                low = max(-bounds[2],-((P[3]-q)//3),-((I[3]-t)//3))
                high = min(bounds[2],(P[3]+q)//3,(I[3]+t)//3)
                for c in range(low,high+1):
                    co = (1,a,b,c,d,e,1)
                    u,v = sum(co),evaluate(co,-1)
                    if min(u,v)<=0:
                        continue
                    if abs(a**4-4*a*a*b+2*b*b+4*a*c-4*d)>P[4]:
                        continue
                    if abs(e**4-4*e*e*d+2*d*d+4*e*c-4*b)>I[4] or not outside(co):
                        continue
                    f = s.Poly.from_list(co,x,domain=s.ZZ)
                    if f.intervals() or not f.is_irreducible:
                        continue
                    stats["irreducible sextics"]+=1
                    z,w = evaluate(co,11),evaluate(co,13)
                    for n,m,val in buckets[u,v]:
                        stats["endpoint-compatible pair/sextic tests"]+=1
                        if val%z:
                            continue
                        stats["pass at 11"]+=1
                        if (cyclovalue(n,13)+cyclovalue(m,13))%w:
                            continue
                        stats["pass at 13"]+=1
                        S = cyclo(n)+cyclo(m)
                        if not S.rem(f).is_zero:
                            continue
                        # Delta=0 here, so use the definition, not the gap gcd.
                        C = s.Poly(1,x,domain=s.ZZ)
                        for g,k in S.factor_list()[1]:
                            if g.is_cyclotomic:
                                C *= g**k
                        Q = S.exquo(C*f)
                        rev = s.Poly.from_list(co[::-1],x,domain=s.ZZ)
                        assert C*f*Q==S and Q.degree()>=6 and Q.rem(rev).is_zero
                        stats["certified hits"]+=1
                        print("EQUAL-DEGREE COUNTEREXAMPLE:",n,m,"f",co,
                              "C",C.as_expr(),"Q",Q.as_expr(),flush=True)
assert stats["irreducible sextics"]==4839
print(dict(stats),"certified equal-degree hits",stats["certified hits"])
```
