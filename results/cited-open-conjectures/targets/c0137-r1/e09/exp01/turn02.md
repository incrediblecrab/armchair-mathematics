```python
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from math import prod
import sympy as sp

# Recheck every surviving mask for x^4-x^2+2, including both signs
# in collided buckets. In the local quotient x^2 is the even root of y^2-y+2.
@lru_cache(None)
def primes(t):
    return tuple(map(int, sp.primerange(2, t + 1)))

def extend(state, old, N):
    if state is None:
        yield None
        seeds = ((L, 1, s) for L in range(max(1, old), N) for s in (-1, 1))
    else:
        seeds = (state,)
    for L, r, s in seeds:
        choices = [r]
        for p in primes((N-1)//L):
            if p > (old-1)//L:
                mult = [v*p for v in choices]
                choices = mult if L % p == 0 else choices + mult
        yield from ((L, v, s) for v in choices)

def residues(k):
    M = 1 << k
    N = 2*k
    y = 0
    for j in range(1, k):
        y += (((y*y-y+2) >> j) & 1) << j
    assert (y*y-y+2) % M == 0 and y % 4 == 2

    def mul(u,v):
        a,b = u
        c,d = v
        return ((a*c+y*b*d) % M, (a*d+b*c) % M)

    powers = [(1,0)]
    for j in range(N):
        a,b = powers[-1]
        powers.append((b*y % M, a))
    assert powers[N] == (0,0)
    factors = {}
    for j, (a,b) in enumerate(powers[1:N], 1):
        u,v = (1-a) % M, -b % M
        deninv = pow((u*u-y*v*v) % M, -1, M)
        factors[j,1] = (u,v)
        factors[j,-1] = (u*deninv % M, -v*deninv % M)
        assert mul(factors[j,1], factors[j,-1]) == (1,0)

    def evaluate(state):
        if state is None:
            return (1,0)
        L,r,s = state
        terms = [(L,s)]
        for p in primes((N-1)//L):
            if r % p == 0:
                terms += [(j*p,-h) for j,h in terms if j*p < N]
        u = (1,0)
        for key in terms:
            u = mul(u, factors[key])
        return u
    return y, evaluate

old, active = 0, [None]
for k in (4,8,12,16,20,24,28,32):
    N, M = 2*k, 1 << k
    y, evaluate = residues(k)
    groups = defaultdict(list)
    for t in active:
        for u in extend(t,old,N):
            groups[evaluate(u)].append(u)
    pairs = [(v,w) for v in groups
             if (w := tuple(-c % M for c in v)) in groups and v <= w]
    active = [u for v in {v for pair in pairs for v in pair} for u in groups[v]]
    old = N

shapes = defaultdict(int)
for v,w in pairs:
    for s in groups[v]:
        for t in groups[w]:
            if s is None or s[0] != 2:
                s1,t1 = t,s
            else:
                s1,t1 = s,t
            L,r,sign = s1
            assert L == 2 and r % 6 == 0 and r % 5 != 0
            if t1 is None:
                assert r == 6
                shapes["12A (all primes of A >31) versus L>=64"] += 1
            else:
                p = r//6
                assert sp.isprime(p) and p >= 7 and t1[0] == 2*p
                shapes[f"12A (least prime of A = {p}) versus L={2*p}"] += 1
print("k=32, x^2 =",y,"mod",M,"; all opposite mask pairs by shape:",dict(sorted(shapes.items())))

# Archimedean bounds after removing the signed core. If the total
# sum of |beta|^j over binomial factors is T<1, both the modulus of
# their signed product and its inverse are at most 1/(1-T).
t = Fraction(27,32)
assert 2*t**4 > 1   # t > |beta| = 2^(-1/4)
T1 = 2*t**128/(1-t)
T2 = t**14/(1-t*t) + t**14/(1-t**14)
for name,T in (("x^4-2x^2+2",T1),("x^4-x^2+2",T2)):
    assert T < Fraction(1,2)
    print(name, "upper bound on sum of binomial tails <",
          Fraction((1000*T.numerator)//T.denominator+1, 1000),
          "; multiplicative error < 2")

x = sp.symbols("x")
def P(a): return sp.Poly(a,x,domain=sp.ZZ)
def phi(n): return P(sp.cyclotomic_poly(n,x))
F1,F2 = P(x**4-2*x**2+2),P(x**4-x**2+2)
for F in (F1,F2):
    print("F =",F.as_expr(),"; core remainders:",
          {h:phi(h).rem(F).as_expr() for h in (4,12,20)})
assert (phi(4)+phi(20)).rem(F1).is_zero
assert (phi(12)**2+P(1)).rem(F1).is_zero
assert (phi(12)+P(1)).rem(F2).is_zero
for h in (4,12,20):
    assert phi(h).nth(0)==1 and phi(h).nth(1)==0 and abs(phi(h).nth(2))==1
S = phi(4)+phi(20)
C = S.gcd(P(x**6-1))
print("exact hit:",S.as_expr(),"; C =",C.as_expr(),"; S/C =",S.exquo(C).as_expr(),
      "; irreducible =",F1.is_irreducible)
```
