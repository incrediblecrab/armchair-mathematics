```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd
import signal
import time
import numpy as np
import sympy as S

start = time.monotonic()
x = S.Symbol("x")
phi = [0] + list(map(int, S.sieve.totientrange(1, 2501)))
bucket = [k for k in range(3, 2501) if phi[k] == 480]
pairs = [(n, m) for n, m in combinations(bucket, 2) if m > 500 and gcd(n, m) == 1]
assert len(pairs) == 106

D = [[2], [0, 1]]
for j in range(2, 241):
    a = [0] + D[-1]
    for i, b in enumerate(D[-2]):
        a[i] -= b
    D.append(a)

@cache
def R(k):
    a = list(map(int, S.cyclotomic_poly(k, x, polys=True).all_coeffs()))
    r = len(a)//2
    assert len(a) == 2*r+1 and a == a[::-1]
    h = [a[r]] + [0]*r
    for j in range(1, r+1):
        if a[r-j]:
            for i, b in enumerate(D[j]):
                h[i] += a[r-j]*b
    return S.Poly.from_list(h[::-1], x, domain=S.ZZ)

# V[j] = Phi_j(2). A necessary cheap filter before exact trace division.
V = [(1 << j)-1 for j in range(2501)]
for j in range(1, 2501):
    for k in range(2*j, 2501, j):
        V[k] //= V[j]

def trim(a):
    n = len(a)
    while n and not a[n-1]:
        n -= 1
    return a[:n]

def division(a, b, p, inv, quotient=False):
    a = a.copy()
    d = len(b)-1
    steps = len(a)-d
    q = np.empty(max(steps, 0), dtype=np.int64) if quotient else None
    ilc = inv[int(b[-1])]
    for i in range(steps-1, -1, -1):
        c = int(a[i+d])*ilc % p
        if c and d:
            a[i:i+d] -= c*b[:-1]
        if quotient:
            q[i] = c
    rem = trim(a[:d] % p)
    if quotient:
        assert len(rem) == 0
        return q
    return rem

def pgcd(a, b, p, inv):
    while len(b) > 1:
        a, b = b, division(a, b, p, inv)
    return b if len(b) else a

def modular_degrees(coeff, p):
    # Distinct-degree factorization. Arrays are ascending, and all matrix
    # entries are reduced modulo p: dot products are bounded by 240*(p-1)^2.
    n = len(coeff)-1
    if p >= n or coeff[0] % p == 0:
        return None
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    f = np.array([int(v % p) for v in reversed(coeff)], dtype=np.int64)
    f = f*inv[int(f[-1])] % p
    if len(pgcd(f, trim(f[1:]*np.arange(1, n+1) % p), p, inv)) != 1:
        return None

    # Rows of red represent x^(n+i) mod f; F[j] represents x^(p*j) mod f.
    red = np.empty((p, n), dtype=np.int64)
    red[0] = (-f[:-1]) % p
    for i in range(1, p):
        red[i] = red[i-1, -1]*red[0]
        red[i, 1:] += red[i-1, :-1]
        red[i] %= p
    F = np.zeros((n, n), dtype=np.int64)
    for j in range(n):
        if p*j < n:
            F[j, p*j] = 1
        else:
            F[j] = F[j-1, -p:] @ red
            F[j, p:] += F[j-1, :-p]
            F[j] %= p
    FT = np.ascontiguousarray(F.T)
    t = np.zeros(n, dtype=np.int64)
    t[1] = 1
    rem, ds, d = f, [], 1
    while 2*d <= len(rem)-1:
        t = (FT @ t) % p
        v = t.copy()
        v[1] = (v[1]-1) % p
        g = pgcd(rem, trim(v), p, inv)
        if len(g) > 1:
            assert (len(g)-1) % d == 0
            ds.extend([d]*((len(g)-1)//d))
            rem = division(rem, g, p, inv, quotient=True)
        d += 1
    if len(rem) > 1:
        ds.append(len(rem)-1)
    assert sum(ds) == n
    return ds

def irreducibility_certificate(coeff):
    n = len(coeff)-1
    possible = (1 << (n+1))-1
    cert = []
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        ds = modular_degrees(coeff, p)
        if ds is None:
            continue
        sums = 1
        for d in ds:
            sums |= sums << d
        if possible & sums != possible:
            cert.append((p, ds))
            possible &= sums
        if possible == 1 + (1 << n):
            return cert
    return None

def scaled_eval(a, t, den):
    v, power = a[0], 1
    for b in a[1:]:
        power *= den
        v = t*v + b*power
    return v

def lift_witness(a):
    prev = None
    for t in range(-16, 17):
        v = scaled_eval(a, t, 8)
        s = (v > 0) - (v < 0)
        if s == 0 and -16 < t < 16:
            return (t, t)
        if prev is not None and s*prev < 0:
            return (t-1, t)
        prev = s

def inspect(n, m):
    H = R(n) + R(m)
    c, h = H.primitive()
    marked = []
    # phi(j)<=480 implies at most five distinct primes, hence j/phi(j)<=77/16.
    for j in range(3, 2311):
        if phi[j] > 2*h.degree() or (V[n]+V[m]) % V[j]:
            continue
        g = R(j)
        e = 0
        while h.degree() >= g.degree():
            q, r = h.div(g, auto=False)
            if not r.is_zero:
                break
            h = q
            e += 1
        if e:
            marked.append((j, e))
    assert H.eval(2) != 0 and H.eval(-2) != 0
    a = list(map(int, h.all_coeffs()))
    cert = irreducibility_certificate(a) if h.degree() else None
    if cert is not None:
        fs = [(h, 1)]
    else:
        unit, fs = h.factor_list()
        assert unit == 1
    check = S.Poly(c, x, domain=S.ZZ)
    for j, e in marked:
        check *= R(j)**e
    for f, e in fs:
        check *= f**e
    assert check == H
    u = sum(e for f, e in fs)
    witness = lift_witness(a) if u == 1 else None
    if (n, m) == (241, 1050):
        print("seed modular degree certificate:", cert,
              "H(-2):", scaled_eval(a, -2, 1),
              "8^120 H(-15/8):", scaled_eval(a, -15, 8), flush=True)
    if u >= 2:
        print("COUNTEREXAMPLE:", (n, m), "scalar:", c, "cyclotomic (j,e):", marked,
              "unmarked (descending trace coefficients,e):",
              [(list(map(int, f.all_coeffs())), e) for f, e in fs], flush=True)
    return u, bool(marked), witness is not None, cert is not None

def expired(*_):
    raise TimeoutError

signal.signal(signal.SIGALRM, expired)
signal.alarm(278)
done = 0
stats = Counter()
try:
    inspect(241, 1050)
    for base in range(0, len(pairs), 30):
        for n, m in pairs[base:base+30]:
            result = inspect(n, m)
            stats[result] += 1
            done += 1
            if result[0] >= 2:
                break
        else:
            print("degree-480 prefix:", done, "elapsed:", round(time.monotonic()-start, 1),
                  "counts (unmarked multiplicity, any marked, lift proven, modular certificate):",
                  sorted(stats.items()), flush=True)
            continue
        break
except TimeoutError:
    print("time limit; next pair:", pairs[done] if done < len(pairs) else None)
finally:
    signal.alarm(0)
print("degree-480 completed prefix:", done, "/", len(pairs), "counts:", sorted(stats.items()), flush=True)
```
