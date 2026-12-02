```python
from math import comb
from sympy import Poly, cyclotomic_poly, isprime, n_order, primerange, symbols

x = symbols("x")

# g lists the coefficients below the implicit monic leading term, low to high.
def times_x(a, g, M):
    t = a[-1]
    b = [v - t*c for v, c in zip([0] + a[:-1], g)]
    return b if M is None else [v % M for v in b]

def square(a, g, M):
    d = len(g)
    b = [0] * (2*d - 1)
    for i, u in enumerate(a):
        b[2*i] += u*u
        for j in range(i):
            b[i+j] += 2*u*a[j]
    for i in range(2*d-2, d-1, -1):
        t = b[i] if M is None else b[i] % M
        for j, c in enumerate(g):
            b[i-d+j] -= t*c
    return b[:d] if M is None else [v % M for v in b[:d]]

def Nrem(q, r, g, M=None):
    a = [1] + [0]*(len(g)-1)
    for bit in bin(q)[2:]:
        a = square(a, g, M)
        if bit == "1":
            a = times_x(a, g, M)
    b = a
    for _ in range(2*r):
        b = times_x(b, g, M)
    R = [u+v+w-z for u,v,w,z in
         zip(times_x(b, g, M), b, times_x(a, g, M), a)]
    R[0] -= 2
    return R if M is None else [v % M for v in R]

# Bit-polynomial arithmetic over F_2.
def red(a, f):
    while a.bit_length() >= f.bit_length():
        a ^= f << (a.bit_length() - f.bit_length())
    return a

def inverse(a, f):
    a, b, u, v = red(a, f), f, 1, 0
    while a != 1:
        assert a
        if a.bit_length() < b.bit_length():
            a, b, u, v = b, a, v, u
        k = a.bit_length() - b.bit_length()
        a ^= b << k
        u ^= v << k
    return red(u, f)

def lift(q, r):
    d = 2*r - 2
    f = sum(1 << j for j in range(0, d+1, 2))  # Phi_r^2 mod 2
    g = [(f >> j) & 1 for j in range(d)]
    inv = inverse(0b1111 << q, f)  # cofactor x^q (x+1)^3 mod 2
    M = 2
    for _ in range(2*d+1):
        R = Nrem(q, r, g, 2*M)
        assert all(v in (0, M) for v in R)
        correction = 0
        for j, v in enumerate(R):
            if v:
                correction ^= inv << j
        correction = red(correction, f)
        g = [c + M*((correction >> j) & 1) for j,c in enumerate(g)]
        M *= 2
    assert M == 1 << (2*d+2)
    return [(v + M//2) % M - M//2 for v in g], M

def test(q, r, seed=False):
    p, d = q+2*r, 2*r-2
    g, M = lift(q, r)
    R = Nrem(q, r, g)  # exact integer remainder, not just a modular screen
    assert all(v % M == 0 for v in R)
    if seed or not any(R):
        G = Poly.from_list([1] + g[::-1], x, domain="ZZ")
        F = Poly(cyclotomic_poly(p, x) + cyclotomic_poly(2*q, x), x, domain="ZZ")
        N = Poly(x**(p+1) + x**p + x**(q+1) - x**q - 2, x, domain="ZZ")
        assert N == F * Poly(x*x-1, x, domain="ZZ")
        assert N.rem(G) == Poly.from_list(R[::-1], x, domain="ZZ")
        C = F.gcd(Poly(x**(2*r)-1, x, domain="ZZ"))
        print("indices", (p, 2*q), "M", M, "G", G.as_expr(),
              "gcd(F,x^(2r)-1)", C.as_expr(),
              "N rem G modulo 65537, low to high", [v % 65537 for v in R],
              flush=True)
        if not any(R):
            assert C.degree() == 0 and F.rem(G).is_zero
            print("EXACT HIT: F = G * (F/G); quotient degree", F.exquo(G).degree(),
                  flush=True)
    bounds_ok = all(abs(c) <= comb(d,j)*3**(d-j) for j,c in enumerate(g))
    return (g[0] == 1, bounds_ok, not any(R))

test(271, 3, seed=True)
for r, limit in [(3, 3000), (5, 1500), (11, 600), (13, 500)]:
    assert n_order(2, r) == r-1
    counts = [0]*4
    for q in primerange(3, limit+1):
        if (q+1) % r == 0 or not isprime(q+2*r):
            continue
        unit, bounded, hit = test(q, r)
        for i, flag in enumerate((True, unit, unit and bounded, hit)):
            counts[i] += flag
    print("r", r, "q <=", limit,
          "[tested, G(0)=1, also within coefficient bounds, exact divisors]",
          counts, flush=True)
```
