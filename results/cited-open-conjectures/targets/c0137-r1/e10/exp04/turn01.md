```python
from collections import Counter
from sympy import Poly, cyclotomic_poly, isprime, primerange, symbols

x = symbols("x")
bases = {k: list(map(int, Poly(cyclotomic_poly(k, x), x).all_coeffs()))
         for k in (3, 7, 15, 35)}

def horner(coeffs, z, modulus=None):
    v = 0
    for c in coeffs:
        v = v*z + c
        if modulus is not None:
            v %= modulus
    return v

def phi_kp_mod(k, p, z, modulus):
    # Phi_kp(z) = Phi_k(z^p)/Phi_k(z). Retain the denominator
    # in the modulus so cancellation does not require invertibility.
    a = horner(bases[k], z)
    assert a > 0 and k % p
    h = a*modulus
    v = horner(bases[k], pow(z, p, h), h)
    assert v % a == 0
    return v//a

def lehmer(y):
    return y**10+y**9-y**7-y**6-y**5-y**4-y**3+y+1

ts = [t for t in range(12, 10001) if isprime(3*t+1) and isprime(t+1)]
print("Family A: admissible t:", len(ts))
# For odd n, Phi_n(x)Phi_n(-x)=Phi_n(x^2). An even divisor of S
# therefore divides Phi_n(x^2)-Phi_m(x^2).
for z in (2, -2, 3):
    modulus = abs(lehmer(-z))
    before = len(ts)
    rr = [(t, (phi_kp_mod(15, 3*t+1, z, modulus)
               - phi_kp_mod(35, t+1, z, modulus)) % modulus) for t in ts]
    ts = [t for t, r in rr if r == 0]
    print("y, |L(-y)|, tested, survivors:", z, modulus, before, len(ts),
          "first nonzero witness:", next(((t, r) for t, r in rr if r), None))
print("A remaining t:", ts)

def D_at_2(L):
    return (1 << (12*L)) - (1 << (8*L)) + (1 << (6*L)) - (1 << (4*L)) + 1

qs = [q for q in primerange(8, 10001) if isprime(3*q-2)]
tested, skipped, hits = Counter(), Counter(), []
example = None
for q in qs:
    p = 3*q-2
    a = (1 << (2*p)) + (1 << p) + 1
    b = sum(1 << (i*q) for i in range(7))
    assert a % 7 == b % 127 == 0
    S2 = a//7 + b//127
    u = 1
    while 2*u < q-1:
        L = u
        while 2*L < q-1:
            if L % 3:
                skipped[L] += 1
            else:
                tested[L] += 1
                r = S2 % D_at_2(L)
                if r == 0:
                    hits.append((q, p, L))
                elif example is None:
                    example = (q, p, L, D_at_2(L), r)
            L *= 7
        u *= 3

print("Family B: prime pairs:", len(qs), "sixth-root exclusions:", sum(skipped.values()),
      "integer remainder tests:", sum(tested.values()))
print("B tested counts by L:", sorted(tested.items()))
print("B first nonzero witness (q,p,L,D(2^L),remainder):", example)
print("B remaining (q,p,L):", hits)
```
