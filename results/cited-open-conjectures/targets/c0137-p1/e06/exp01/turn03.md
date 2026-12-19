```python
from collections import defaultdict
from functools import lru_cache
import sympy as s
from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_monic, gf_sqf_p

x, t = s.symbols("x t")
Z = s.ZZ

@lru_cache(None)
def phi(n):
    return s.Poly(s.cyclotomic_poly(n, x), x, domain=Z)

# Check all actual prime specializations of the seed through h=25,
# including the first two distinct-index pairs beyond the paper's grid.
hs = [h for h in range(1, 26) if s.isprime(6*h+1) and s.isprime(4*h+1)
      and 5 % (6*h+1) and 7 % (4*h+1)]
Dmax = 24*max(hs)
assert Dmax <= 600
# phi(r)^2 >= r/2. For phi(r) <= 600 we have r <= 720000, hence at
# most seven distinct prime divisors and r/phi(r) <= 510510/92160 < 6.
R = 6*Dmax
at2 = [0]+[(1 << r)-1 for r in range(1, R+1)]
for r in range(1, R+1):
    for m in range(2*r, R+1, r):
        at2[m] //= at2[r]

def strip(S):
    Q = S
    value = int(S.eval(2))
    removed = []
    for r in range(1, 6*S.degree()+1):
        if value % at2[r]:
            continue
        f = phi(r)
        e = 0
        while Q.degree() >= f.degree() and Q.rem(f).is_zero:
            Q = Q.exquo(f)
            e += 1
        if e:
            removed.append((r,e))
    assert S == Q*s.prod(phi(r)**e for r,e in removed)
    return Q, removed

def trace(Q):
    d = Q.degree()//2
    assert Q.degree() == 2*d and Q.all_coeffs() == Q.all_coeffs()[::-1]
    T = s.Poly(t,t,domain=Z)
    L0, L1 = s.Poly(2,t,domain=Z), T
    U = s.Poly(Q.nth(d),t,domain=Z)
    for i in range(1,d+1):
        U += Q.nth(d+i)*L1
        L0, L1 = L1, T*L1-L0
    return U

def modular_certificate(U):
    d = U.degree()
    possible = (1 << (d+1))-1
    trivial = 1 | (1 << d)
    witness = []
    for p in s.primerange(3,128):
        f = [Z(int(c)%p) for c in U.all_coeffs()]
        if not f[0]:
            continue
        f = gf_monic(f,p,Z)[1]
        if not gf_sqf_p(f,p,Z):
            continue
        ds = []
        for F,k in gf_ddf_zassenhaus(f,p,Z):
            ds.extend([k]*((len(F)-1)//k))
        assert sum(ds) == d
        bits = 1
        for k in ds:
            bits |= bits << k
        if possible & bits != possible:
            witness.append((p,sorted(ds)))
            possible &= bits
        if possible == trivial:
            break
    return possible == trivial, witness

H = defaultdict(int)
for i in range(5):
    for j in range(7):
        H[i+j,6*i] += 1
        H[i+j,4*j] += 1

print("Seed admissible h <= 25:", hs, flush=True)
for h in hs:
    n, m = 5*(6*h+1), 7*(4*h+1)
    coeff = defaultdict(int)
    for (i,j),c in H.items():
        coeff[i+h*j,] += c
    S = s.Poly.from_dict(dict(coeff),x,domain=Z).exquo(phi(5)*phi(7))
    assert S == phi(n)+phi(m)
    Q, removed = strip(S)
    print("h,n,m, removed(order,multiplicity), stripped degree, content:",
          h,n,m,removed,Q.degree(),Q.content(),flush=True)
    if not Q.degree():
        assert Q.as_expr() == 2
        continue
    U = trace(Q)
    ok, cert = modular_certificate(U)
    print("  trace degree; irreducible; certificate (prime, factor degrees):",
          U.degree(),ok,cert,flush=True)
    # If the irreducible trace lifts reducibly, the primitive lift is,
    # up to sign, F(x)*rev(F)(x). Its value at 1 must be a signed square.
    value = abs(int(Q.primitive()[1].eval(1)))
    if not s.integer_nthroot(value,2)[1]:
        print("  reciprocal-pair split impossible: primitive |Q(1)| =",value,flush=True)
        continue
    # Alternatively, one real trace root in (-2,2) suffices.
    prev = None
    for j in range(-127,128):
        sign = s.sign(U.eval(s.Rational(j,64)))
        if not sign or (prev is not None and sign != prev):
            print("  real trace-root witness: j, denominator, sign at j/64, preceding sign =",
                  j,64,sign,prev,flush=True)
            break
        prev = sign
    else:
        print("  lift not certified",flush=True)
```
