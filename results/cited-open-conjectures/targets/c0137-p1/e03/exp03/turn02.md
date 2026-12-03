```python
from math import prod
import numpy as np
import sympy as sp

x = sp.Symbol("x")
cases = [(s, int(4*sp.totient(s)+1)) for s in range(65, 201, 2)
         if sp.mobius(s) and sp.isprime(4*sp.totient(s)+1)]
cases.sort(key=lambda z: (z[0] != 85, z[0]))
D = max(p-1 for s, p in cases)
# Six distinct primes would give phi >= 5760. With at most five,
# j/phi(j) <= 2310/480 < 5, so this covers every possible order.
assert D < prod(q-1 for q in (2, 3, 5, 7, 11, 13))
limit = 5*D
phi = [0] + list(sp.sieve.totientrange(1, limit+1))
at2 = [(1 << j)-1 for j in range(limit+1)]
for j in range(1, limit+1):
    for m in range(2*j, limit+1, j):
        at2[m] //= at2[j]

def strip(S):
    N = int(S.eval(2))
    orders = []
    for j in range(1, 5*S.degree()+1):
        if phi[j] > S.degree() or N % at2[j]:
            continue
        C = sp.Poly(sp.cyclotomic_poly(j, x, polys=True), x, domain=sp.ZZ)
        while not N % at2[j]:
            Q, R = S.div(C)
            if not R.is_zero:
                break
            S, N = Q, N//at2[j]
            orders.append(j)
    assert int(S.eval(2)) == N
    return S, orders

def trace(S):
    c = list(map(int, S.all_coeffs()))
    d = S.degree()//2
    assert len(c) == 2*d+1 and c == c[::-1]
    a = [c[d]] + [0]*d
    prev, cur = [2], [0, 1]
    for j in range(1, d+1):
        for i, v in enumerate(cur):
            a[i] += c[d-j]*v
        nxt = [0]+cur
        for i, v in enumerate(prev):
            nxt[i] -= v
        prev, cur = cur, nxt
    return a

def real_witness(a):
    prev = None
    for j in range(-63, 64):
        v, scale = a[-1], 1
        for c in reversed(a[:-1]):
            scale *= 32
            v = v*j + c*scale
        sign = (v > 0) - (v < 0)
        if not sign:
            return (j, j, 32)
        if prev is not None and sign != prev:
            return (j-1, j, 32)
        prev = sign

# Exact distinct-degree factorization at square-free primes. All convolutions
# have <= 385 summands of size < 200**2, safely inside signed int64.
I = np.int64
def trim(a):
    nz = np.flatnonzero(a)
    return a[:nz[-1]+1] if len(nz) else a[:0]

def monic(a, q):
    return a*pow(int(a[-1]), -1, q) % q

def divrem(a, b, q):
    assert b[-1] == 1
    n = len(b)-1
    u = a.copy()
    v = np.zeros(max(0, len(a)-n), dtype=I)
    for i in reversed(range(len(v))):
        v[i] = u[n+i] % q
        if v[i]:
            u[i:i+n+1] -= v[i]*b
    return trim(v), trim(u[:n] % q)

def gcd(a, b, q):
    while len(b):
        b = monic(b, q)
        a, b = b, divrem(a, b, q)[1]
    return monic(a, q)

def mulmod_for(f, q):
    n = len(f)-1
    rev = f[::-1]
    inv = np.zeros(n, dtype=I)
    inv[0] = 1
    for i in range(1, n):
        inv[i] = -(rev[1:i+1] @ inv[i-1::-1]) % q
    def mul(a, b):
        if not len(a) or not len(b):
            return np.empty(0, dtype=I)
        w = np.convolve(a, b) % q
        z = len(w)-n
        if z > 0:
            quot = (np.convolve(w[::-1][:z], inv[:z])[:z] % q)[::-1]
            w = (w[:n] - np.convolve(quot, f)[:n]) % q
        return trim(w)
    return mul

def degrees(a, q):
    f = monic(np.array([v % q for v in a], dtype=I), q)
    n = len(f)-1
    if len(gcd(f, trim(f[1:]*np.arange(1, n+1, dtype=I) % q), q)) != 1:
        return None
    h = np.array([0, 1], dtype=I)
    ds, i = [], 1
    mul = mulmod_for(f, q)
    while 2*i <= len(f)-1:
        v, e = np.array([1], dtype=I), q
        base = h
        while e:
            if e & 1:
                v = mul(v, base)
            e >>= 1
            if e:
                base = mul(base, base)
        h = v
        z = np.zeros(max(2, len(h)), dtype=I)
        z[:len(h)] = h
        z[1] -= 1
        g = gcd(f, trim(z % q), q)
        if len(g) > 1:
            assert (len(g)-1) % i == 0
            ds += [i]*((len(g)-1)//i)
            f, r = divrem(f, g, q)
            assert not len(r)
            if 2*(i+1) <= len(f)-1:
                h = divrem(h, f, q)[1]
                mul = mulmod_for(f, q)
        i += 1
    if len(f) > 1:
        ds.append(len(f)-1)
    assert sum(ds) == n
    return ds

P = sp.Poly(x**4-x+2, x)
Pr = sp.Poly(2*x**4-x**3+1, x)
den = sp.Poly((x**4+1)*(x-1), x)
print("rows: s, p, stripped orders with multiplicity, residual trace degree, certificate", flush=True)
for s, p in cases:
    c = [int(v)+1 for v in sp.cyclotomic_poly(8*s, x, polys=True).all_coeffs()]
    S = sp.Poly.from_list(c, x, domain=sp.ZZ)
    assert S.degree() == p-1 and S.content() == 1
    Q, cyclo = strip(S)
    a = trace(Q)
    n = len(a)-1
    if sp.isprime(s):
        # P has no zeros in |x|<=1: x-x^4=2 would force x=1 and x^4=-1.
        # Thus Pr/P has modulus <1 in the disk, and the identity below
        # excludes every off-circle root of the reciprocal S.
        assert den*S == sp.Poly(x**p, x)*Pr-P
        print(s, p, cyclo, n, "unit-circle identity verified", flush=True)
        continue
    mask = (1 << (n+1))-1
    cert = []
    for q in sp.primerange(3, 200):
        ds = degrees(a, q)
        if ds is None:
            continue
        bits = 1
        for z in ds:
            bits |= bits << z
        if (mask & bits) != mask:
            mask &= bits
            cert.append((q, ds))
        if mask.bit_count() == 2:
            break
    print(s, p, cyclo, n, "possible degrees", [i for i in range(n+1) if mask >> i & 1],
          "real trace root witness (lo,hi,den)", real_witness(a),
          "modular degrees", cert, flush=True)
```
