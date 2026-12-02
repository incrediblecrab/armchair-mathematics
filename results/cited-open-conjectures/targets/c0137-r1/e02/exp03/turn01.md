```python
from math import factorial, gcd, prod
import sympy as s
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_strip, gf_rem, gf_pow_mod, gf_sub, gf_gcd

x = s.symbols("x")
X = s.Poly(x, x, domain=ZZ)
primes = list(s.primerange(503, 20001))
P = prod(primes)
print("Primes per m:", len(primes), flush=True)

def critical_values(A, B):
    # V(t) = Res_x(t-A, B) = Res_x(B, t-A), since deg B is even.
    d = B.degree()
    assert d % 2 == 0
    values = [int((t - A).resultant(B)) for t in range(d + 1)]
    V, falling = 0 * X, X**0
    for j in range(d + 1):
        c, r = divmod(values[0], factorial(j))
        assert r == 0
        V += c * falling
        falling *= X - j
        values = [b - a for a, b in zip(values, values[1:])]
    assert V.degree() == d and V.LC() == B.LC()**A.degree()
    assert V.eval(-1) == (-1 - A).resultant(B)
    return V

def modular_gcd(A, D, exponent, ell):
    # Monic gcd(D, x^exponent-A) over F_ell, coefficients highest first.
    def coeffs(f):
        return gf_strip([ZZ(int(a) % ell) for a in f.all_coeffs()])
    modulus = coeffs(D)
    if not modulus:
        return None
    if len(modulus) == 1:
        return [1]
    u = gf_pow_mod([ZZ.one, ZZ.zero], exponent, modulus, ell, ZZ)
    v = gf_rem(coeffs(A), modulus, ell, ZZ)
    return list(map(int, gf_gcd(modulus, gf_sub(u, v, ell, ZZ), ell, ZZ)))

unresolved = []
for m in (15, 21, 33, 35, 55, 77):
    phi = s.Poly(s.cyclotomic_poly(m, x), x, domain=ZZ)
    A = 1 - (X - 1) * phi
    B = A.diff()
    V = critical_values(A, B)
    # By the root-product formula, Res(V,B) = Res(B,B(A)).
    R = int(V.resultant(B))
    if m == 15:
        assert R == B.resultant(B.compose(A))
    window = gcd(R, P)
    exceptional = [p for p in primes if window % p == 0]
    assert prod(exceptional) == window
    print("m =", m, "|R| bits =", abs(R).bit_length(), "R mod 1000000007 =",
          R % 1000000007, "exceptional =", exceptional if R else "all", flush=True)
    if 0 < abs(R).bit_length() <= 512:
        print("  exact R =", R)
    survivors = []
    for p in exceptional:
        g = modular_gcd(A, B, p, p)
        if g == [1]:
            continue
        assert g is not None
        H = X * B - p * A
        # x^p-A is monic, so every monic rational common factor is
        # integral and retains its degree modulo every auxiliary prime.
        witness = next((ell for ell in s.primerange(3, 257)
                        if modular_gcd(A, H, p, ell) == [1]), None)
        survivors.append((p, g, witness))
        if witness is None:
            unresolved.append((m, p))
    print("  survivors (p, monic gcd mod p, prime certifying Q-gcd=1):",
          survivors, flush=True)
print("Pairs needing a characteristic-zero factor:", unresolved, flush=True)
```
