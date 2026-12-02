```python
import math
import time
import numpy as np
import sympy as sp

x = sp.Symbol("x")
seeds = (79, 97, 139, 157)

def phi(k):
    return sp.cyclotomic_poly(k, x, polys=True).set_domain(sp.ZZ)

# Exact Phi_k(2) values. Trial division finds factors; irreducibility of
# the leftover will independently certify that none were missed.
limit = 6 * 4 * (max(seeds) - 1)
at2 = [(1 << k) - 1 for k in range(limit + 1)]
for k in range(1, limit + 1):
    for j in range(2*k, limit + 1, k):
        at2[j] //= at2[k]

def trace(F):
    a = list(map(int, reversed(F.all_coeffs())))
    d = (len(a) - 1) // 2
    assert len(a) == 2*d + 1 and a == a[::-1]
    h = [a[d]] + [0]*d
    u, v = [2], [0, 1]
    for j in range(1, d + 1):
        for i, c in enumerate(v):
            h[i] += a[d+j] * c
        w = [0] + v
        for i, c in enumerate(u):
            w[i] -= c
        u, v = v, w
    rebuilt = [0] * len(a)
    for j, c in enumerate(h):
        for i in range(j+1):
            rebuilt[d-j+2*i] += c * math.comb(j, i)
    assert rebuilt == a
    return h  # ascending coefficients

def sign_witness(h):
    for b in (1, 2, 4, 8, 16, 32, 64):
        prev = None
        for a in range(-2*b, 2*b + 1):
            z, scale = h[-1], 1
            for c in reversed(h[:-1]):
                scale *= b
                z = z*a + c*scale
            s = (z > 0) - (z < 0)
            if s == 0 and abs(a) < 2*b:
                return ("root", a, b)
            if prev is not None and prev*s < 0:
                return ("bracket numerators, denominator, signs", a-1, a, b, prev, s)
            prev = s

def trim(a):
    i = len(a)
    while i and not a[i-1]:
        i -= 1
    return a[:i]

def divrem(a, b, p):
    m = len(b)-1
    assert m >= 0
    if len(a) < len(b):
        return a[:0], a
    a = a.copy()
    q = np.zeros(len(a)-m, dtype=np.int64)
    inv = pow(int(b[-1]), -1, p)
    for j in range(len(q)-1, -1, -1):
        c = int(a[j+m])*inv % p
        q[j] = c
        if c and m:
            a[j:j+m] -= c*b[:m]
    return q, trim(a[:m] % p)

def gcd(a, b, p):
    while len(b):
        a, b = b, divrem(a, b, p)[1]
    return a * pow(int(a[-1]), -1, p) % p

def factor_degrees(h, p):
    f = np.array([c % p for c in h], dtype=np.int64)
    assert f[-1]
    f = f * pow(int(f[-1]), -1, p) % p
    if len(gcd(f, trim(f[1:]*np.arange(1, len(f)) % p), p)) > 1:
        return None
    X = np.array([0, 1], dtype=np.int64)
    v, k, degs = X, 1, []
    while 2*k <= len(f)-1:
        def mul(a, b):
            if not len(a) or not len(b):
                return X[:0]
            return divrem(trim(np.convolve(a, b) % p), f, p)[1]
        power = v
        for bit in bin(p)[3:]:
            power = mul(power, power)
            if bit == "1":
                power = mul(power, v)
        v = power
        diff = np.zeros(max(2, len(v)), dtype=np.int64)
        diff[:len(v)] = v
        diff[1] = (diff[1]-1) % p
        g = gcd(f, trim(diff), p)
        if len(g) > 1:
            assert (len(g)-1) % k == 0
            degs.extend([k]*((len(g)-1)//k))
            f, r = divrem(f, g, p)
            assert not len(r)
            v = divrem(v, f, p)[1]
        k += 1
    if len(f) > 1:
        degs.append(len(f)-1)
    assert sum(degs) == len(h)-1
    return degs

for q in seeds:
    start = time.monotonic()
    p = 2*q-1
    n, m = 3*p, 10*q
    assert sp.isprime(q) and sp.isprime(p)
    S = phi(n) + phi(m)
    P = S
    N = int(P.eval(2))
    cyclo = []
    removed = sp.Poly(1, x, domain=sp.ZZ)
    for k in range(1, 6*S.degree()+1):
        if N % at2[k]:
            continue
        C = phi(k)
        while P.degree() >= C.degree() and P.rem(C).is_zero:
            P = P.exquo(C)
            removed *= C
            N //= at2[k]
            cyclo.append(k)
    assert removed*P == S
    h = trace(P)
    d = len(h)-1
    witness = sign_witness(h)
    content = math.gcd(*h)
    print("PAIR", (n, m), "q", q, "cyclotomic indices with multiplicity", cyclo,
          "leftover degree", P.degree(), "trace degree, LC, content", (d, h[-1], content),
          "lift witness", witness, flush=True)

    possible = (1 << (d+1)) - 1
    target = 1 | (1 << d)
    for ell in sp.primerange(3, 140):
        if h[-1] % ell == 0:
            continue
        degrees = factor_degrees(h, ell)
        if degrees is not None:
            sums = 1
            for j in degrees:
                sums |= sums << j
            if possible & sums != possible:
                possible &= sums
                print("  prime", ell, "factor degrees", degrees,
                      "surviving proper degrees", possible.bit_count()-2, flush=True)
        if possible == target or time.monotonic()-start > 62:
            break
    print("  RESULT:", "one irreducible non-cyclotomic factor"
          if possible == target and witness and h[-1] != content else "unresolved",
          "seconds", round(time.monotonic()-start, 2), flush=True)
```
