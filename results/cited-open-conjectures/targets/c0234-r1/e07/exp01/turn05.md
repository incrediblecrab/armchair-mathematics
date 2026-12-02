```python
from math import prod
import sympy as S

t, z = S.symbols("t z")
R = S.ZZ.poly_ring(t)

# Halve the peel without changing the construction. With J=[[0,1],[H,0]],
# P = -(M-I)J^{-1}/z^11 = [[-B,z*(D/H-s^5)],[-z*D,-C/H]].
# det(P)=1 and tr(PJ)=-H*z^11, so M=P*(J*P*J^{-1}).
# The first ten peels of P are determined by its first column. If they
# have the full degree staircase, the last factor is U(z): P12 has degree
# 11, P11 degree 10, both with leading coefficient -1.
N = [
    (t+2)**7,
    (5*t-1)*(t+2)**6,
    (10*t**3+71*t**2+43*t+3)*(t+2)**4,
    (10*t**5+34*t**4+719*t**3+789*t**2+140*t-10)*(t+2)**2,
    5*t**7+191*t**6-2726*t**5+1884*t**4+9455*t**3+5175*t**2+425*t+35
]
# N[j] is the coefficient of (s-1)^j in D*(t+2)^7/t.
f = S.Poly((z*z-1)**5,z,domain=R)
g = S.Poly(z*sum(n*(z*z-1)**i for i,n in enumerate(N)),z,domain=R)
stair = f.subresultants(g)
assert [h.degree() for h in stair] == list(range(10,-1,-1))

# Principal subresultants specialize as determinants. Their joint
# nonvanishing is exactly the no-degree-skip criterion; include poles
# and excluded parameters separately. Work with primitive factors before
# reducing mod p, so Frobenius multiplicities cannot lose any roots.
factors = {S.Poly(a,t,domain=S.ZZ) for a in (t,t+1,t+2)}
contents = set()
for h in stair[1:]:
    lc = S.Poly(h.LC(),t,domain=S.ZZ)
    unit, fs = lc.factor_list()
    if abs(unit)!=1:
        contents.update(S.factorint(abs(int(unit))))
    factors.update(a for a,n in fs)
assert not contents, contents
factors = sorted(factors,key=lambda a:(a.degree(),tuple(a.all_coeffs())))
bad = prod(factors,start=S.Poly(1,t,domain=S.ZZ))
print("Primitive exceptional factors (coefficients highest degree first):",
      [list(a.all_coeffs()) for a in factors],flush=True)
print("Degree of squarefree exceptional polynomial over Q:",bad.degree(),flush=True)

for c in (1,3):
    exc = set()
    for a in factors:
        val = abs(int(a.eval(c)))
        assert val
        exc.update(S.factorint(val))
    print("c =",c,"exceptional primes =",sorted(exc),flush=True)

def good_count(p,d):
    q = p**d
    b = bad.set_modulus(p)
    assert not b.is_zero
    if b.degree()==0:
        return q
    v = S.Poly(t,t,modulus=p)
    a, n, r = v, q, S.Poly(1,t,modulus=p)
    while n:
        if n&1:
            r = (r*a).rem(b)
        a,n = (a*a).rem(b),n>>1
    return q-b.gcd(r-v).degree()

expected = {4:2,7:0,8:0,9:0,27:6,32:20,49:34}
for q, want in expected.items():
    (p,d), = S.factorint(q).items()
    got = good_count(int(p),int(d))
    assert got==want,(q,got,want)
print("Exact root counts match every prior exhaustive parameter sweep.",flush=True)

# For q>deg(bad), at least one parameter works automatically in every
# characteristic: a product of primitive Z[t] factors never vanishes
# identically modulo a prime. Exhaust every remaining field by root count.
small = {}
for p in S.primerange(2,bad.degree()+1):
    d = 1
    while p**d <= bad.degree():
        q = int(p**d)
        if q>=4:
            small[q] = good_count(int(p),d)
        d += 1
print("(q, exact number of successful parameters) under degree bound:",
      sorted(small.items()),flush=True)
print("All q>=4 with no successful admissible parameter:",
      sorted(q for q,n in small.items() if not n),flush=True)
```
