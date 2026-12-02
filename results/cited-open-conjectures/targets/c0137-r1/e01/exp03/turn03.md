```python
import math
from functools import lru_cache
import sympy as s

u, v = s.symbols("u v")
A = lambda t: t**4 - t**2 + 1
B = lambda t: (t-1)**2 * (t+1)
G = s.Poly(A(u)*A(u*v**2) - u*v*B(u)*B(u*v**2), u, v)
terms = G.terms()
P15 = s.Poly(s.cyclotomic_poly(15, u), u)
assert s.expand(A(u**2) - u*B(u**2)) == P15.as_expr()
assert s.expand(A(u)**2 - u*B(u)**2) == P15.as_expr()
# With k=(q-1)/2, G(u,u^k) = Phi_15(u)*E_q(u).
for q in (7, 11, 113):
    f = s.cyclotomic_poly(15*q, u, polys=True)
    E = s.Poly.from_dict({(i//2,): c for (i,), c in f.terms() if i%2 == 0}, u)
    assert s.Poly(G.as_expr().subs(v, u**((q-1)//2)), u) == P15*E

# If u has order N and v=u^k, a Galois conjugate of (u,v) is:
# N odd: (u^2,v^2); N=2 mod 4: (-u^2,+/-v^2); 4|N: (-u,+/-v).
# Thus Phi_N divides a nonzero elimination resultant R(u).
# We only need its degree bound and two exact integer evaluations.
@lru_cache(None)
def phi_value(n, t):
    num = den = 1
    for d in s.divisors(n):
        mu = s.mobius(n//d)
        if mu == 1:
            num *= t**d - 1
        elif mu == -1:
            den *= t**d - 1
    assert num % den == 0
    return num//den

maxD = 4*G.degree(u)*G.degree(v)
limit = 2*maxD**2  # phi(N)^2 >= N/2, prime power by prime power
tot = list(range(limit+1))
for p in range(2, limit+1):
    if tot[p] == p:
        for i in range(p, limit+1, p):
            tot[i] -= tot[i]//p
orders = set()
for e, su, sv, kind in [(2,1,1,"odd"), (2,-1,1,"twice odd"),
                         (2,-1,-1,"twice odd"), (1,-1,1,"4|N"), (1,-1,-1,"4|N")]:
    D = 2*e*G.degree(u)*G.degree(v)
    vals = []
    for t in (2, 3):
        F = s.Poly(G.as_expr().subs(u,t), v)
        J = s.Poly(G.as_expr().subs({u:su*t**e, v:sv*v**e}, simultaneous=True), v)
        assert F.degree() == G.degree(v) and J.degree() == e*G.degree(v)
        vals.append(int(F.resultant(J)))
    assert any(vals)
    cand = [n for n in range(1,2*D**2+1) if tot[n] <= D
            and {"odd": n%2==1, "twice odd": n%4==2, "4|N": n%4==0}[kind]
            and all(R % phi_value(n,t) == 0 for t,R in zip((2,3), vals))]
    orders.update(cand)
    print("transform", (e,su,sv), "degree bound", D, "possible orders", cand, flush=True)

# Test the remaining orders for EVERY prime q>5, not just small q.
# At N=15 the denominator vanishes simply; the numerator must vanish
# twice. Its logarithmic derivative u*d/du at a primitive Nth root is
# affine in j when k=k0+Nj.
hits = []
for n in sorted(orders):
    P = s.cyclotomic_poly(n, u, polys=True).set_domain(s.QQ)
    def rem(k, derivative):
        expr = sum(c*((i+k*h) if derivative else 1)*u**((i+k*h)%n)
                   for (i,h),c in terms)
        return s.Poly(expr, u, domain=s.QQ).rem(P)
    for k0 in range(n):
        q0 = 2*k0+1
        g = math.gcd(q0, 2*n)
        if g > 1 and not (g == q0 and g > 5 and s.isprime(g)):
            continue
        if not rem(k0, False).is_zero:
            continue
        if n != 15:
            hits.append((n, q0 if g>1 else (q0,2*n)))
            continue
        intercept = rem(k0, True)
        slope = rem(k0+n, True) - intercept
        if slope.is_zero:
            if intercept.is_zero:
                hits.append((n,(q0,2*n)))
        else:
            d = slope.degree()
            j = -intercept.nth(d)/slope.nth(d)
            if j.is_integer and j >= 0 and (intercept+j*slope).is_zero:
                q = q0 + 2*n*int(j)
                if q > 5 and s.isprime(q):
                    hits.append((n,q))
print("All possible cyclotomic factors (order, prime or residue class):", hits)

# Uniform lift obstruction: if a root alpha of an irreducible monic E is
# beta^r in Q(alpha), beta is integral of the same degree. Its minimal
# polynomial is E mod r, by Frobenius. The rth Newton sum of two monic
# polynomials congruent mod r agrees mod r^2: as a coefficient polynomial
# it is (-c1)^r plus r times an integral polynomial.
# Necessarily S_1(E)=S_r(minpoly(beta)) == S_r(E) (mod r^2).
# E is reciprocal; for q>=11 its first six coefficients come from
# the even coefficients of 1/Phi_15(x), since Phi_15(x^q)=1+O(x^q).
series = s.series(1/P15.as_expr(), u, 0, 11).removeO().expand()
c = [series.coeff(u,2*i) for i in range(6)]
S = [0]
for j in range(1,6):
    S.append(-j*c[j] - sum(c[i]*S[j-i] for i in range(1,j)))
print("All q>=11: leading coefficients", c, "Newton sums S1..S5", S[1:])
print("Necessary zero residues (S_r-S_1) mod r^2:",
      [(r, (S[r]-S[1]) % (r*r)) for r in (2,3,5)])
```
