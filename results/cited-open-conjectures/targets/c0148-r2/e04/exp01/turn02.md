```python
from collections import Counter
from functools import cache
from math import comb, factorial, prod
import numpy as np
from sympy import isprime

n = 12
mus = [(5, 4, 2, 1), (5, 3, 2, 1, 1)]

def partitions(s, cap):
    if s == 0:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for tail in partitions(s-a, a):
            yield (a,) + tail

parts = list(partitions(n, n))

def dominated(lam, mu):
    return all(sum(lam[:i]) <= sum(mu[:i]) for i in range(1, n+1))

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    r = len(lam)
    beta = tuple(x+r-1-i for i, x in enumerate(lam))
    ans = 0
    for i, x in enumerate(beta):
        y = x-rho[0]
        if y < 0 or y in beta:
            continue
        moved = sorted(beta[:i]+beta[i+1:]+(y,), reverse=True)
        nu = tuple(v for j, b in enumerate(moved) if (v := b-r+1+j) > 0)
        ans += (-1)**sum(y < b < x for b in beta) * chi(nu, rho[1:])
    return ans

X = np.array([[chi(lam, rho) for rho in parts] for lam in parts], dtype=np.int64)
cs = np.array([factorial(n)//prod(a**m*factorial(m) for a, m in Counter(rho).items())
               for rho in parts], dtype=np.int64)
assert len(parts) == 77 and np.array_equal((X*cs) @ X.T, factorial(n)*np.eye(77, dtype=np.int64))

def monic_integral_column(G, lead, p):
    # Orthogonal to every strictly lower Schur function; leading Schur coefficient (1.1).
    m = len(G)-1
    B = np.column_stack((G[:m, :m], (-lead*G[:m, -1]) % p))
    for k in range(m):
        if B[k, k] == 0:
            choices = np.flatnonzero(B[k+1:, k])
            if not len(choices):
                return None
            j = k+1+int(choices[0])
            B[[k, j]] = B[[j, k]]
        B[k, k:] = B[k, k:]*pow(int(B[k, k]), -1, p) % p
        factors = B[:, k].copy()
        factors[k] = 0
        B[:, k:] = (B[:, k:]-factors[:, None]*B[k, k:]) % p
    out = np.append(B[:, -1], lead)
    assert np.all((G[:-1]*out % p).sum(axis=1) % p == 0)
    return out

def interpolate(xs, values, p):
    # Vector-valued Newton interpolation, returned in the ordinary power basis.
    V = np.array(values, dtype=np.int64)
    dd = V.reshape(len(xs), -1).copy()
    for i in range(1, len(xs)):
        inv = np.array([pow(xs[j]-xs[j-i], -1, p) for j in range(i, len(xs))], dtype=np.int64)
        dd[i:] = (dd[i:]-dd[i-1:-1])*inv[:, None] % p
    c = dd[-1:].copy()
    for j in reversed(range(len(xs)-1)):
        b = np.zeros((len(c)+1, c.shape[1]), dtype=np.int64)
        b[1:] = c
        b[:-1] -= xs[j]*c
        b[0] += dd[j]
        c = b % p
    return c.reshape(V.shape)

def evaluate(c, x, p):
    y = np.zeros_like(c[0])
    for a in c[::-1]:
        y = (y*x+a) % p
    return y

@cache
def factors(x, p, inverse):
    f = [0]+[(1-pow(x, i, p)) % p for i in range(1, n+1)]
    if inverse:
        if 0 in f[1:]:
            return None
        f = [0]+[pow(v, -1, p) for v in f[1:]]
    return np.array([prod(f[i] for i in rho) % p for rho in parts], dtype=np.int64)

primes = [998244353, 1000000007, 1000000009]
assert all(isprime(p) for p in primes)
# Vandermonde extraction in r<=12 variables applied to (2.5) bounds even
# the *sum* of absolute bivariate coefficients by r! (2r)^12.
bound = factorial(n)*(2*n)**n
assert prod(primes) > 2*bound
at_one = {}
for mu in mus:
    ideal = [lam for lam in parts if lam != mu and dominated(lam, mu)]+[mu]
    Y = X[[parts.index(lam) for lam in ideal]]
    cells = [(w-j, 1+sum(v >= j for v in mu[i+1:]))
             for i, w in enumerate(mu) for j in range(1, w+1)]
    A, S = sum(a for a, b in cells), sum(b for a, b in cells)
    M = 1
    C = np.zeros((A+1, S+1, len(ideal)), dtype=object)
    for p in primes:
        qdata = []
        skipped = 0
        for q in range(2, A+4):
            ts, data = [], []
            num = cs*factors(q, p, False) % p
            t = 1
            while len(ts) < S+2:
                t += 1
                den = factors(t, p, True)
                if den is None:
                    skipped += 1
                    continue
                G = (((Y*(num*den % p)) % p) @ Y.T) % p
                lead = prod(1-pow(q, a, p)*pow(t, b, p) % p for a, b in cells) % p
                col = monic_integral_column(G, lead, p)
                if col is None:
                    skipped += 1
                    continue
                ts.append(t)
                data.append(col)
            tc = interpolate(ts[:-1], data[:-1], p)
            assert np.array_equal(evaluate(tc, ts[-1], p), data[-1])
            qdata.append(tc)
        R = interpolate(list(range(2, A+3)), qdata[:-1], p)
        assert np.array_equal(evaluate(R, A+3, p), qdata[-1])
        C += M*((R.astype(object)-C)*pow(M, -1, p) % p)
        M *= p
        print("CRT", mu, p, "singular nodes skipped", skipped, flush=True)
    C = np.where(C > M//2, C-M, C)
    for j, lam in enumerate(ideal):
        r = len(lam)
        assert sum(abs(v) for v in C[:, :, j].flat) <= factorial(r)*(2*r)**n
    print("mu", mu, "bidegree bounds", (A, S), "CRT modulus", M)
    for h in range(1, 9):
        # q^(hS) J(q,q^-h), then exact division by (1-q)^12=(q-1)^12.
        F = np.zeros((A+h*S+1, len(ideal)), dtype=object)
        for b in range(S+1):
            start = h*(S-b)
            F[start:start+A+1] += C[:, b]
        for _ in range(n):
            F = np.cumsum(F, axis=0)
            assert not F[-1].any()
            F = F[:-1]
        totals = F.sum(axis=0)
        assert totals[-1] == prod(h*b-a for a, b in cells)
        flagged = [j for j, v in enumerate(totals) if v <= 0]
        cancels = [ideal[j] for j in flagged if F[:, j].any()]
        neg = np.argwhere(F < 0)
        print("h", h, "dominated q=1 flags", len(flagged), "nonzero flagged polynomials", cancels,
              "negative digits", len(neg), "positive digits", int((F > 0).sum()))
        if len(neg):
            d, j = map(int, neg[0])
            print("CERTIFICATE", mu, h, ideal[j], d, F[d, j])
        if h == 1:
            at_one[mu] = {lam: tuple(F[:, j]) for j, lam in enumerate(ideal) if F[:, j].any()}
            lam = (4, 3, 2, 2, 1)
            print("h=1 checkpoint", lam, [(d, v) for d, v in enumerate(F[:, ideal.index(lam)]) if v])
print("Full h=1 Schur vectors equal for the two inputs:", at_one[mus[0]] == at_one[mus[1]])
```
