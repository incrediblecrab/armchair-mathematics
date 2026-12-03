```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import sympy as s

x,t = s.symbols("x t")

@cache
def cy(j):
    return s.Poly(s.cyclotomic_poly(j,x),x,domain=s.ZZ)

# A reducible reciprocal divisor of degree <=6 with no irreducible
# non-cyclotomic reciprocal constituent can only contribute a quadratic
# Q and its distinct reversal: odd-degree constituents have real roots.
# Their product's leading coefficient divides 2, so up to reversal
# Q=x^2+b*x+2 with b^2<8. Both roots have modulus sqrt(2).
# The Mobius error for Q is <= 2*2^omega(j)*log(2+sqrt(2)).
# Hence R_j=1 forces phi(j)/2^omega(j)<4 and j<480.
indices = [j for j in range(3,480)
           if s.totient(j) < 4*2**len(s.factorint(j))]
groups = defaultdict(list)
for j in indices:
    groups[int(s.totient(j))].append(j)
pairs = {p for group in groups.values() for p in combinations(group,2)}
# Include all even-resultant mirror exceptions for constituent degree <=2.
pairs |= {(n,2*n) for k in (1,2) for n in s.divisors(2**k-1) if n>1}
print("quadratic-and-reversal search: indices",len(indices),"max",max(indices),
      "pairs",len(pairs))
hits = []
for b in range(-2,3):
    Q = s.Poly(x*x+b*x+2,x,domain=s.ZZ)
    Qrev = s.Poly(2*x*x+b*x+1,x,domain=s.ZZ)
    assert Q.is_irreducible and Q != Qrev
    remainders = {j:cy(j).rem(Q) for p in pairs for j in p}
    for n,m in sorted(pairs):
        if (remainders[n]+remainders[m]).is_zero:
            S = cy(n)+cy(m)
            assert S.rem(Q*Qrev).is_zero
            print("COUNTEREXAMPLE candidate",n,m,"exact factorization",S.factor_list())
            hits.append((b,n,m))
print("quadratic-and-reversal hits:",hits)

# Independently recover the full cyclotomic parts, multiplicities, and
# the number of unit-circle roots at all 14 irreducible-factor hits.
ordinary = [(3,4),(4,6),(5,8),(8,10),(5,12),(7,9),(8,12),(10,12),
            (14,18),(16,20),(7,18),(9,14),(15,16),(16,30)]
torsion = {cy(j):j for j in range(1,129) if s.totient(j)<=8}
profile = Counter()
for n,m in ordinary:
    S = cy(n)+cy(m)
    content,fac = S.factor_list()
    residual = [(F,e) for F,e in fac if not F.is_cyclotomic]
    assert len(residual)==1
    F,e = residual[0]
    assert e==content==1 and F.LC()==2 and F.is_irreducible
    C = S.exquo(F)
    stripped = [(torsion[P],i) for P,i in fac if P.is_cyclotomic]
    assert C==s.Poly(1,x)*s.prod(cy(j)**i for j,i in stripped)
    d = F.degree()//2
    L = [2,t]
    while len(L)<=d:
        L.append(t*L[-1]-L[-2])
    G = s.Poly(F.nth(d)+sum(F.nth(d+j)*L[j] for j in range(1,d+1)),t)
    assert s.Poly(s.expand(x**d*G.as_expr().subs(t,x+1/x)),x)==F
    u = int(G.count_roots(-2,2))
    profile[F.degree(),u] += 1
    print((n,m),"cyclotomic indices and exponents",sorted(stripped),
          "irreducible residual trace",G.all_coeffs(),"unit pairs",u)
print("profile (residual degree, unit-circle pairs):",sorted(profile.items()))
```
