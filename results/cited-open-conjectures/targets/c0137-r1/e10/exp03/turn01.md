```python
import time
import numpy as np
import sympy as sp

try:
    from flint import nmod_poly
except ImportError:
    nmod_poly = None

def modular_factors(a, p):
    if nmod_poly is not None:
        f = nmod_poly([v % p for v in a], p)
        return [list(map(int, h.coeffs())) for h, e in f.factor()[1] for _ in range(e)]

    # Berlekamp factorization. All polynomial arrays are in ascending order.
    f = np.array(a, dtype=np.int64) % p
    n = len(f) - 1
    def trim(v):
        nz = np.flatnonzero(v)
        return v[:int(nz[-1])+1] if len(nz) else v[:0]
    def rem(u, v):
        u = u.copy()
        m = len(v) - 1
        inv = pow(int(v[-1]), -1, p)
        for j in range(len(u)-1, m-1, -1):
            c = int(u[j]) * inv % p
            if c:
                u[j-m:j] = (u[j-m:j] - c*v[:m]) % p
        return trim(u[:m])
    def gcd(u, v):
        v = trim(v)
        while len(v):
            u, v = v, rem(u, v)
        return u * pow(int(u[-1]), -1, p) % p

    if len(gcd(f, np.arange(1, n+1)*f[1:] % p)) != 1:
        return None

    T = np.empty((p, n), dtype=np.int64)
    T[0] = -f[:-1] % p
    for i in range(1, p):
        v = T[i-1]
        T[i] = (np.r_[0, v[:-1]] - v[-1]*f[:-1]) % p
    v = np.zeros(n, dtype=np.int64)
    v[0] = 1
    M = np.empty((n, n), dtype=np.uint8)
    for j in range(n):
        M[:, j] = v
        M[j, j] = (int(v[j])-1) % p
        v = (np.r_[np.zeros(p, dtype=np.int64), v[:-p]] + v[-p:] @ T) % p

    piv, free = [], []
    scalars = np.arange(p, dtype=np.uint16)[:, None]
    for j in range(n):
        r = len(piv)
        nz = np.flatnonzero(M[r:, j])
        if not len(nz):
            free.append(j)
            continue
        i = r + int(nz[0])
        if i != r:
            M[[r, i]] = M[[i, r]]
        row = M[r, j:].astype(np.uint16) * pow(int(M[r, j]), -1, p) % p
        M[r, j:] = row
        multiples = (scalars * row % p).astype(np.uint8)
        block = M[r+1:, j:]
        block -= multiples[block[:, 0]]
        # For p < 128, this also corrects wrapped negative uint8 differences.
        np.minimum(block, block + np.uint8(p), out=block)
        piv.append(j)

    K = np.zeros((n, len(free)), dtype=np.int64)
    K[free, np.arange(len(free))] = 1
    for r in reversed(range(len(piv))):
        j = piv[r]
        K[j] = -(M[r, j+1:].astype(np.int64) @ K[j+1:]) % p

    factors = [f]
    for h in K.T:
        if len(factors) == len(free):
            break
        pieces = []
        for g in factors:
            t = rem(trim(h), g)
            if len(t) <= 1:
                pieces.append(g)
                continue
            const = int(t[0])
            for c in range(p):
                t[0] = (const-c) % p
                b = gcd(g, t)
                if len(b) > 1:
                    pieces.append(b)
        factors = pieces
    assert len(factors) == len(free) and sum(len(g)-1 for g in factors) == n
    return [g.tolist() for g in factors]

x = sp.Symbol("x")
def phi(d):
    return sp.cyclotomic_poly(d, x, polys=True).as_poly(x, domain=sp.ZZ)

def test(P, Q):
    n, m = 33*P, 35*Q
    A, B = phi(n), phi(m)
    S = A+B
    gap = abs(A.degree()-B.degree())
    small = S.rem(sp.Poly(x**gap-1, x, domain=sp.ZZ))
    C = sp.Poly(1, x, domain=sp.ZZ)
    orders = []
    for d in sp.divisors(gap):
        h = phi(d)
        if small.rem(h).is_zero:
            orders.append(d)
            C *= h
    R = S.exquo(C)
    N = R.degree()
    a = list(map(int, reversed(R.all_coeffs())))
    E, F = int(R.eval(1)), int(R.eval(-1))
    assert R*C == S and a[-1] == 1 and a[0] == 2 and E > 0 and F > 0
    print("PAIR", (n,m), "gap", gap, "cyclotomic orders", orders,
          "deg R", N, "R(0,1,-1)", (a[0],E,F), flush=True)

    # Every monic divisor is positive on the real line. In a split one
    # divisor has constant 1; it need not be the smaller-degree divisor.
    possible = set(range(2, N, 2))
    for ell in (31, 43, 47, 53, 59, 61):
        fac = modular_factors(a, ell)
        if fac is None:
            print("  skipped nonsquarefree prime", ell, flush=True)
            continue
        sig = sorted((len(g)-1, g[0] % ell, sum(g) % ell,
                      (sum(g[::2])-sum(g[1::2])) % ell) for g in fac)
        assert sum(t[0] for t in sig) == N
        targets = {(1, u % ell, v % ell) for u in sp.divisors(E)
                   for v in sp.divisors(F) if (u-v) % 2 == 0}
        states = {(0,1,1,1)}
        for deg,c,u,v in sig:
            states |= {(d+deg, b*c % ell, s*u % ell, t*v % ell)
                       for d,b,s,t in states}
        possible &= {d for d,b,s,t in states if (b,s,t) in targets}
        print("  mod", ell, "(deg,g(0),g(1),g(-1))", sig,
              "surviving degrees", sorted(possible), flush=True)
        if not possible:
            print("  IRREDUCIBLE over Q", flush=True)
            return
    print("  UNRESOLVED; modular survivors are not factors", flush=True)

start = time.monotonic()
print("backend:", "FLINT" if nmod_poly is not None else "NumPy Berlekamp", flush=True)
for P,Q in [(71,59), (41,43), (167,139), (23,19), (59,61), (71,73)]:
    if time.monotonic()-start > 210:
        break
    test(P,Q)
```
