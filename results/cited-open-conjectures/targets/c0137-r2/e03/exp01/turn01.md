```python
from functools import cache
from time import monotonic
import numpy as np
import sympy as sp

try:
    from flint import nmod_poly, fmpz_poly
except ImportError:
    nmod_poly = None

start = monotonic()
x = sp.Symbol("x")

@cache
def phi(n):
    return sp.Poly(sp.cyclotomic_poly(n, x, polys=True), x, domain=sp.ZZ)

cases = []
for p in sp.primerange(2, 61):
    for h in range(2, 31, 2):
        for k in range(h + 2, 31, 2):
            a, b, c = p + h, p + k, p + h + k
            if h*k > 144 or not all(map(sp.isprime, (a, b, c))):
                continue
            n, m = p*c, a*b
            if m > 500 and (a-1)*(b-1) <= 1000:
                cases.append((n, m, p, h, k))
cases.sort(key=lambda t: ((t[0], t[1]) != (527, 551), t[1], t[0]))

rows = []
for n, m, p, h, k in cases:
    S = phi(n) + phi(m)
    assert phi(m).degree() - phi(n).degree() == h*k
    C = S.gcd(sp.Poly(x**(h*k) - 1, x, domain=sp.ZZ))
    orders = [j for j in sp.divisors(h*k) if C.rem(phi(j)).is_zero]
    assert C == sp.prod((phi(j) for j in orders), start=sp.Poly(1, x, domain=sp.ZZ))
    R = S.exquo(C)
    assert C*R == S and R.LC() == 1
    rows.append((n, m, R))
    print("GCD", (n, m), "parameters", (p, h, k), "Phi orders", orders,
          "residual degree", R.degree(), flush=True)
print("Eligible pairs:", len(rows), flush=True)

# Exact distinct-degree factorization for installations without python-flint.
# Arrays are in ascending coefficient order; all arithmetic is integral.
def trim(a):
    nz = np.flatnonzero(a)
    return a[:int(nz[-1])+1] if nz.size else a[:0]

def qr(a, b, ell):
    r = a.copy()
    d = len(b)-1
    inv = pow(int(b[-1]), -1, ell)
    q = np.zeros(max(0, len(a)-d), dtype=np.int64)
    for i in range(len(q)-1, -1, -1):
        v = int(r[i+d])*inv % ell
        q[i] = v
        if v:
            r[i:i+d+1] -= v*b
    return q, trim(r[:d] % ell)

def gcdp(a, b, ell):
    a, b = trim(a), trim(b)
    while len(b) > 1:
        a, b = b, qr(a, b, ell)[1]
    if len(b):
        return np.ones(1, dtype=np.int64)
    return a * pow(int(a[-1]), -1, ell) % ell

def degrees(coeff, ell):
    if nmod_poly is not None:
        _, fac = nmod_poly(coeff, ell).factor()
        return sorted(int(g.degree()) for g, e in fac for _ in range(e))

    f = np.array(coeff, dtype=np.int64) % ell
    d = len(f)-1
    if len(gcdp(f, np.arange(1, d+1)*f[1:] % ell, ell)) != 1:
        return None  # Skip this prime, not the rational polynomial.

    # T applies Frobenius modulo f. rev_inv accelerates products modulo f.
    T = np.empty((d, d), dtype=np.int64)
    u = np.zeros(d, dtype=np.int64)
    u[0] = 1
    for j in range(d):
        T[:, j] = u
        for _ in range(ell):
            top = int(u[-1])
            u[1:] = u[:-1]
            u[0] = 0
            if top:
                u = (u - top*f[:-1]) % ell
    rev_inv = np.zeros(d, dtype=np.int64)
    rev_inv[0] = 1
    for j in range(1, d):
        rev_inv[j] = -(rev_inv[:j] @ f[d-j:d]) % ell

    def mulmod(a, b):
        w = np.convolve(a, b) % ell
        qrev = np.convolve(w[d:][::-1], rev_inv[:d-1])[:d-1] % ell
        return (w[:d] - np.convolve(qrev[::-1], f[:d])[:d]) % ell

    v = np.zeros(d, dtype=np.int64)
    v[1] = 1
    X = v.copy()
    rem, lo, ds = f, 1, []
    while 2*lo <= len(rem)-1:
        hi = min(lo+15, (len(rem)-1)//2)
        diffs = []
        for i in range(lo, hi+1):
            v = (T @ v) % ell
            w = (v-X) % ell
            prod = mulmod(prod, w) if diffs else w
            diffs.append(w)
        g = gcdp(rem, prod, ell)
        if len(g) > 1:
            rem, r = qr(rem, g, ell)
            assert not len(r)
            for i, w in enumerate(diffs, lo):
                if len(g) == 1:
                    break
                if len(g)-1 < 2*i:
                    ds.append(len(g)-1)
                    break
                t = gcdp(g, w, ell)
                count, residue = divmod(len(t)-1, i)
                assert residue == 0
                if count:
                    ds.extend([i]*count)
                    g, r = qr(g, t, ell)
                    assert not len(r)
        lo = hi+1
    if len(rem) > 1:
        ds.append(len(rem)-1)
    assert sum(ds) == d
    return sorted(ds)

settled = []
for n, m, R in rows:
    d = R.degree()
    coeff = list(map(int, reversed(R.all_coeffs())))
    possible = (1 << (d+1)) - 1
    for ell in sp.primerange(2, 74):
        if monotonic()-start > 280:
            break
        ds = degrees(coeff, ell)
        if ds is None:
            continue
        assert sum(ds) == d
        mask = 1
        for j in ds:
            mask |= mask << j
        if possible & mask != possible:
            print("WITNESS", (n, m), "prime", ell, "factor degrees", ds, flush=True)
        possible &= mask
        if possible == (1 | (1 << d)):
            print("IRREDUCIBLE over Q", (n, m), "degree", d, flush=True)
            settled.append((n, m))
            break
    if (n, m) not in settled and nmod_poly is not None and monotonic()-start < 270:
        F = fmpz_poly(coeff)
        unit, fac = F.factor()
        product = fmpz_poly([int(unit)])
        for G, e in fac:
            product *= G**e
        assert product == F
        if sum(e for G, e in fac) > 1:
            print("COUNTEREXAMPLE", (n, m), "factors (ascending coefficients, multiplicity)",
                  [(list(map(int, G.coeffs())), e) for G, e in fac], flush=True)
            break
        settled.append((n, m))
        print("IRREDUCIBLE by integer factorization", (n, m), flush=True)
    if monotonic()-start > 280:
        break
print("Certified irreducible:", len(settled), "of", len(rows))
print("Not certified irreducible:", [(n, m) for n, m, _ in rows if (n, m) not in settled])
```
