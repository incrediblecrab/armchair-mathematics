```python
import sympy as s
import numpy as np
from functools import cache
from itertools import count

x, t = s.symbols("x t")
qs = sorted((q for q in s.primerange(89, 252) if s.isprime(2*q-1)),
            key=lambda q: (q != 139, q))
Dmax = 4*(max(qs)-1)
primes = list(s.primerange(2, Dmax+2))

@cache
def phi(k):
    return s.Poly.from_list(s.cyclotomic_poly(k, x, polys=True).all_coeffs(), x, domain=s.ZZ)

# Enumerate every k with totient(k) <= bound, using increasing prime powers.
def orders(bound, start=0, k=1):
    yield k
    for j in range(start, len(primes)):
        r = primes[j]
        cost, power = r-1, r
        if cost > bound:
            break
        while cost <= bound:
            yield from orders(bound//cost, j+1, k*power)
            cost *= r
            power *= r

def div2(a, b):
    q = 0
    while (j := a.bit_length()-b.bit_length()) >= 0:
        q ^= 1 << j
        a ^= b << j
    return q, a

@cache
def phi2(k):
    if k == 1:
        return 3
    r = next(iter(s.factorint(k)))
    v = k//r
    a = phi2(v)
    b = int(("0"*(r-1)).join(bin(a)[2:]), 2)
    if v % r == 0:
        return b
    q, rem = div2(b, a)
    assert rem == 0
    return q

z = s.Poly(t, t, domain=s.ZZ)
C = [s.Poly(2, t, domain=s.ZZ), z]
while len(C) <= Dmax//2:
    C.append(z*C[-1]-C[-2])

def trace(f):
    a = f.all_coeffs()
    d = f.degree()//2
    assert len(a) == 2*d+1 and a == a[::-1]
    h = s.Poly(a[d], t, domain=s.ZZ)
    for j in range(1, d+1):
        if a[d-j]:
            h += C[j]*a[d-j]
    return h

# Exact distinct-degree factorization mod ell. Frobenius is a linear map.
def pattern(h, ell):
    f = np.array([int(a)%ell for a in reversed(h.all_coeffs())], dtype=np.int64)
    if not f[-1]:
        return None
    f = (f*pow(int(f[-1]), -1, ell)) % ell
    n = len(f)-1

    def trim(a):
        while len(a) and a[-1] == 0:
            a = a[:-1]
        return a

    def divrem(a, b):
        a = a.copy()
        q = np.zeros(max(0, len(a)-len(b)+1), dtype=np.int64)
        inv = pow(int(b[-1]), -1, ell)
        for j in reversed(range(len(q))):
            c = (int(a[j+len(b)-1])*inv) % ell
            if c:
                q[j] = c
                a[j:j+len(b)] -= c*b
        return q, trim(a[:len(b)-1] % ell)

    def gcd(a, b):
        while len(b) > 1:
            a, b = b, divrem(a, b)[1]
        return b if len(b) else a

    if len(gcd(f, trim(f[1:]*np.arange(1, n+1) % ell))) != 1:
        return None
    M = np.empty((n, n), dtype=np.int64)
    v = np.zeros(n, dtype=np.int64)
    v[0] = 1
    for j in range(n):
        M[j] = v
        for _ in range(ell):
            c = v[-1]
            v[1:] = v[:-1]
            v[0] = 0
            v = (v-c*f[:-1]) % ell
    X = np.zeros(n, dtype=np.int64)
    X[1] = 1
    u, w, degrees = X, f, []
    for k in count(1):
        if len(w)-1 < 2*k:
            if len(w) > 1:
                degrees.append(len(w)-1)
            break
        u = (u @ M) % ell
        g = gcd(w, trim((u-X) % ell))
        deg = len(g)-1
        if deg:
            assert deg % k == 0
            degrees.extend([k]*(deg//k))
            w, rem = divrem(w, g)
            assert not len(rem)
    assert sum(degrees) == n
    return degrees

def interior_witness(h):
    for den in (1, 2, 4, 8, 16, 32):
        last = None
        for a in range(-2*den, 2*den+1):
            u = s.Rational(a, den)
            sign = s.sign(h.eval(u))
            if sign == 0 and -2 < u < 2:
                return ("root", str(u))
            if last is not None and sign*last[1] < 0:
                return (str(last[0]), int(last[1]), str(u), int(sign))
            last = u, sign
    return None

print("eligible q:", qs, flush=True)
for q in qs:
    p = 2*q-1
    F = phi(3*p) + phi(5*q)
    assert F.degree() == 4*(q-1) and F.eval(1) == F.eval(-1) == 2
    bits = int("".join(str(int(a)%2) for a in F.all_coeffs()), 2)
    assert bits
    G, removed = F, []
    for k in sorted(orders(F.degree())):
        if div2(bits, phi2(k))[1]:
            continue
        H = phi(k)
        mult = 0
        while True:
            quotient, rem = G.div(H, auto=False)
            if not rem.is_zero:
                break
            G = quotient
            mult += 1
        if mult:
            h0 = trace(H)
            roots = h0.count_roots(-2, 2)
            assert h0.LC() == 1 and roots == h0.degree()
            removed.append((k, mult, int(roots)))
    h = trace(G)
    assert h.content() == 1 and h.LC() == 2
    print("q,p,n,m =", (q,p,3*p,5*q),
          "removed (order,multiplicity,Sturm count) =", removed,
          "residual trace degree =", h.degree(),
          "interior sign witness =", interior_witness(h), flush=True)

    # Every proper rational factorization has a factor of degree <= deg(h)/2.
    # At every good prime that degree must be a subset sum of the pattern.
    possible = (1 << (h.degree()//2+1))-2
    for ell in s.primerange(3, 60):
        ds = pattern(h, ell)
        if ds is None:
            continue
        sums = 1
        for e in ds:
            sums |= sums << e
        new = possible & sums
        if new != possible:
            print("  prime", ell, "factor degrees", ds,
                  "remaining proper degrees", new.bit_count(), flush=True)
        possible = new
        if not possible:
            break
    print("  IRREDUCIBLE" if not possible else
          ("  UNRESOLVED", [i for i in range(1,h.degree()//2+1) if possible >> i & 1]),
          flush=True)
```
