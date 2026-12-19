```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import factorial, prod

import numpy as np
from sympy import nextprime

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def character_data(mu):
    n = sum(mu)
    cycles = list(partitions(n, n))
    ideal = [p for p in cycles if all(x <= y for x, y in
                                     zip(accumulate(p), accumulate(mu)))]
    assert ideal[0] == mu
    # Conjugating every Schur index multiplies each character column
    # by its sign character, which cancels in every Gram matrix.
    def beads(p):
        return sum(1 << (sum(a > j for a in p) + 3-j) for j in range(4))

    @cache
    def moves(b, r):
        out = []
        for j in range(r, b.bit_length()):
            u, v = 1 << j, 1 << (j-r)
            if b & u and not b & v:
                height = (b & (u-v)).bit_count()
                out.append((b ^ u ^ v, (-1)**height))
        return out

    @cache
    def chi(b, rho):
        if not rho:
            return int(b == 15)
        return sum(s * chi(c, rho[1:]) for c, s in moves(b, rho[0]))

    X = np.array([[chi(beads(p), rho) for rho in cycles] for p in ideal],
                 dtype=np.int64)
    chi.cache_clear()
    moves.cache_clear()
    class_size = [factorial(n) // prod(a**m * factorial(m)
                                      for a, m in Counter(rho).items())
                  for rho in cycles]
    p = 1000003
    Y = X % p
    weights = np.array([s % p for s in class_size], dtype=np.int64)
    assert np.array_equal(((Y * weights % p) @ Y.T) % p,
                          (factorial(n) % p) * np.eye(len(ideal), dtype=np.int64))
    return ideal, cycles, X, class_size

def invmod(A, p):
    m = len(A)
    T = np.concatenate((A.copy(), np.eye(m, dtype=np.int64)), axis=1)
    for j in range(m):
        piv = np.flatnonzero(T[j:, j])
        if not len(piv):
            return None
        i = j + int(piv[0])
        if i != j:
            T[[j, i]] = T[[i, j]]
        row = T[j] * pow(int(T[j, j]), -1, p) % p
        T = (T - T[:, j, None] * row) % p
        T[j] = row
    return T[:, m:]

def moments(mu, k, data):
    ideal, cycles, X, class_size = data
    m, n = len(ideal), sum(mu)
    cells = [a-1-j + k*(1 + sum(b > j for b in mu[i+1:]))
             for i, a in enumerate(mu) for j in range(a)]
    D = sum(a-1 for a in cells)
    L = sum(a*a-1 for a in cells)
    Q = sum(a**4-1 for a in cells)
    B = prod(cells)
    assert B*L % 3 == B*(5*L*L-2*Q) % 15 == 0
    top = (B, B*L//3, B*(5*L*L-2*Q)//15)

    # Work with exp(-Dh) F(exp(2h)). Its even derivatives are
    # A_j = 2^j C_j. W0, W2, W4 include the common factor n! k^n
    # and correspond to the centered Gram derivatives G, 3G'', 15G''''.
    W = [[], [], []]
    for rho, s in zip(cycles, class_size):
        w = s * k**(n-len(rho))
        u = (1-k*k) * sum(a*a for a in rho)
        v = (k**4-1) * sum(a**4 for a in rho)
        for col, val in zip(W, (w, w*u, w*(5*u*u+2*v))):
            col.append(val)

    Xexact = X.astype(object)
    Wexact = [np.array(col, dtype=object) for col in W]
    def exact_action(i, v):
        return Xexact @ (Wexact[i] * (Xexact.T @ v))

    residues = np.zeros((3, m), dtype=object)
    modulus, p = 1, 1000000
    for _ in range(40):
        p = int(nextprime(p))
        Y = X % p
        w = [np.array([a % p for a in col], dtype=np.int64) for col in W]
        G = ((Y*w[0] % p) @ Y.T) % p
        H = invmod(G[1:, 1:], p)
        if H is None:
            continue

        def action(i, x):
            return Y @ (w[i] * (Y.T @ x % p) % p) % p

        def solve(t, rhs):
            x = np.empty(m, dtype=np.int64)
            x[0] = t % p
            x[1:] = H @ ((rhs - G[1:, 0]*x[0]) % p) % p
            return x

        a = solve(top[0], 0)
        b = solve(top[1], -pow(3, -1, p)*action(1, a)[1:])
        c = solve(top[2], -pow(15, -1, p) *
                  ((30*action(1, b)[1:] + action(2, a)[1:]) % p))
        V = np.array([a, b, c])
        delta = (V - np.asarray(residues % p, dtype=np.int64)) * pow(modulus, -1, p) % p
        residues += delta.astype(object) * modulus
        modulus *= p
        A = np.where(residues > modulus//2, residues-modulus, residues)
        if tuple(A[:, 0]) != top:
            continue
        a, b, c = A
        # The integer residuals, not the size or stability of CRT lifts,
        # certify the result. The lower G0 block is positive definite.
        if (all(exact_action(0, a)[1:] == 0) and
            all((3*exact_action(0, b) + exact_action(1, a))[1:] == 0) and
            all((15*exact_action(0, c) + 30*exact_action(1, b) +
                 exact_action(2, a))[1:] == 0)):
            return D, [tuple(map(int, row)) for row in A.T]
    raise ArithmeticError("CRT did not produce an exact residual certificate")

for r in (3, 4, 5):
    mu = (4,) + (3,)*r + (2, 1)
    data = character_data(mu)
    for k in (3, 4):
        D, jets = moments(mu, k, data)
        failures, kurt, support = [], [], []
        zeros = strict = 0
        for lam, (a, b, c) in zip(data[0], jets):
            det, slack = a*c-b*b, D*D*b-c
            zeros += (a == b == c == 0)
            strict += min(a, b, c, det, slack) > 0
            if min(a, b, c, det, slack) < 0:
                failures.append((lam, (a,b,c), det, slack))
            if b > 0:
                kurt.append((Fraction(a*c, b*b), lam, (a,b,c)))
                support.append((Fraction(c, D*D*b), lam))
        print("r,k,D,targets,strict,zero_jets,failures:",
              r, k, D, len(jets), strict, zeros, len(failures), flush=True)
        if kurt:
            print("min A0*A4/A2^2, lambda, doubled-center jet:", min(kurt))
            print("max A4/(D^2*A2), lambda:", max(support))
        if failures:
            print("obstructions (lambda, jet, determinant, support slack):", failures)
```
