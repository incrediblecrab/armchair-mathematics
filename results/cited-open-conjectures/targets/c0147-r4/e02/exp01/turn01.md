```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, zip_longest
from math import comb, factorial, lcm, prod

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def dominated(lam, mu):
    return all(v <= 0 for v in accumulate(
        a-b for a, b in zip_longest(lam, mu, fillvalue=0)))

@cache
def chi(lam, rho):
    # Murnaghan-Nakayama via beta numbers: s_lam = sum chi(lam,rho) p_rho/z_rho.
    if not rho:
        return int(not lam)
    L = len(lam)
    beta = [a+L-1-i for i, a in enumerate(lam)]
    total = 0
    for i, b in enumerate(beta):
        v = b-rho[0]
        if v < 0 or v in beta:
            continue
        height = sum(v < x < b for x in beta)
        new = sorted(beta[:i] + [v] + beta[i+1:], reverse=True)
        nu = tuple(x+1+j-L for j, x in enumerate(new) if x+1+j > L)
        total += (-1)**height * chi(nu, rho[1:])
    return total

def setup(mu):
    n = sum(mu)
    shapes = sorted(partitions(n, n))
    ideal = [s for s in shapes if dominated(s, mu)]
    assert ideal[-1] == mu
    z = [prod(r**m * factorial(m) for r, m in Counter(s).items()) for s in shapes]
    X = [[chi(s, r) for r in shapes] for s in ideal]
    terms = [[[(h, a*b) for h, (a, b) in enumerate(zip(X[i], X[j])) if a and b]
              for j in range(i, len(ideal))] for i in range(len(ideal))]
    return shapes, ideal, z, terms

def monic(data, k, q, p=0):
    # LDL^T is monic Gram-Schmidt. Schurs are monic unitriangular over monomials.
    shapes, ideal, z, terms = data
    n, d = sum(ideal[-1]), len(ideal)
    A = [sum(q**(r*j) for j in range(k)) for r in range(n+1)]
    den = [zr * prod(A[r] for r in rho) for zr, rho in zip(z, shapes)]
    if p:
        if any(v % p == 0 for v in den):
            return None
        weights = [pow(v, -1, p) for v in den]
        scale = lambda v: v % p
    else:
        common = lcm(*den)
        weights = [common//v for v in den]
        scale = lambda v: Fraction(v, common)
    G = [[0]*i + [scale(sum(c*weights[h] for h, c in term)) for term in row]
         for i, row in enumerate(terms)]
    for i in range(d-1):
        row = G[i]
        if row[i] == 0:
            if p:
                return None
            raise ArithmeticError("Zero pivot in a positive definite rational Gram matrix")
        inv = pow(row[i], -1, p) if p else 1/row[i]
        for j in range(i+1, d):
            dest = G[j]
            a = row[j]*inv % p if p else row[j]*inv
            dest[i] = a
            if a:
                for h in range(j, d):
                    v = dest[h] - a*row[h]
                    dest[h] = v % p if p else v
    x = [0]*(d-1) + [1]
    for i in reversed(range(d-1)):
        v = -sum(G[j][i]*x[j] for j in range(i+1, d))
        x[i] = v % p if p else v
    return x

def exponents(mu, k):
    return [r-j + k*(1+sum(s >= j for s in mu[i+1:]))
            for i, r in enumerate(mu) for j in range(1, r+1)]

groups = []
for mu in [(5, 4, 2, 1), (5, 4, 3, 1)]:
    data = setup(mu)
    ideal = data[1]
    for k in (3, 4, 5):
        e = exponents(mu, k)
        c1 = [v*prod(e) for v in monic(data, k, 1)]
        ids = [i for i, v in enumerate(c1) if not v]
        print("mu,k,number scanned,number zero at 1:", mu, k, len(ideal), len(ids))
        if ids:
            scale2 = prod(2**h-1 for h in e)
            x2 = monic(data, k, 2)
            for i in ids:
                c2 = x2[i]*scale2
                print("mu,lambda,k,C(1),C(2):", mu, ideal[i], k, c1[i], c2)
                if c2:
                    raise SystemExit
            groups.append((mu, k, data, ids, e))

# Recover the entire numerator B(q)=(1-q)^n C(q) by certified interpolation.
# In (2.5), maj <= sum binom(mu_i,2), coinv <= n(mu), neg <= n.
# In n variables, alternant extraction of [s_lambda] has at most n! terms,
# and each monomial coefficient sums at most (2n)^n signed superfillings.
# Hence every integer coefficient of B has absolute value <= n! (2n)^n.
p = 2**127 - 1  # Mersenne prime

def evaluate(f, x):
    v = 0
    for c in reversed(f):
        v = (v*x+c) % p
    return v

for mu, k, data, ids, e in groups:
    n = sum(mu)
    D = sum(comb(r, 2) for r in mu) + k*(n + sum(i*r for i, r in enumerate(mu)))
    H = factorial(n)*(2*n)**n
    assert 2*H < p
    polys = [[0]*(D+1) for i in ids]
    basis = [1]
    q = 1
    while len(basis) <= D+1:
        q += 1
        x = monic(data, k, q, p)
        if x is None:
            continue
        scale = prod(1-pow(q, h, p) for h in e) % p
        inv = pow(evaluate(basis, q), -1, p)
        for f, i in zip(polys, ids):
            a = (x[i]*scale - evaluate(f, q))*inv % p
            if a:
                for j, b in enumerate(basis):
                    f[j] = (f[j]+a*b) % p
        basis = [(-q*basis[0]) % p] + [
            (basis[j-1]-q*basis[j]) % p for j in range(1, len(basis))
        ] + [basis[-1]]
    print("mu,k,degree bound,interpolation points,height bound:", mu, k, D, D+1, H)
    for f, i in zip(polys, ids):
        lifted = [a if 2*a < p else a-p for a in f]
        assert all(abs(a) <= H for a in lifted)
        print("mu,lambda,k,exact B(q) {degree:coefficient}:", mu, data[1][i], k,
              {j: a for j, a in enumerate(lifted) if a})
```
