```python
from math import factorial, prod
from hashlib import sha256
import numpy as np
from sympy import isprime

I = tuple(range(24))
targets = (I, tuple(j for j in range(48, 75) if j not in {52, 53, 67}))

def integer_det(A):
    A = [row[:] for row in A]
    sign = prev = 1
    for k in range(len(A) - 1):
        t = next((t for t in range(k, len(A)) if A[t][k]), None)
        if t is None:
            return 0
        if t != k:
            A[k], A[t] = A[t], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, len(A)):
            for j in range(k + 1, len(A)):
                u = A[i][j] * pivot - A[i][k] * A[k][j]
                A[i][j], rem = divmod(u, prev)
                assert rem == 0
        prev = pivot
    return sign * A[-1][-1]

def direct(J, q):
    f = {n: prod(n + 1 - h + h*q for h in range(1, n + 1))
         for n in {i+j for i in I for j in J}}
    return integer_det([[f[i+j] for j in J] for i in I])

def fcoeff(n):
    c = [1]
    for h in range(1, n + 1):
        b = n + 1 - h
        c = [b*x + h*y for x, y in zip(c + [0], [0] + c)]
    return c

def transform(x, roots, rev, p):
    n = len(roots)
    y = np.ascontiguousarray(x[..., rev])
    m = 2
    while m <= n:
        v = y.reshape(-1, m)
        a, b = v[:, :m//2], v[:, m//2:]
        t = (b * roots[:n//2:n//m]) % p
        b[:] = (a + p - t) % p
        a[:] = (a + t) % p
        m *= 2
    return y

def inverses(v, p):
    # Replace zero lanes temporarily; their determinants are handled with pivoting.
    a = np.where(v == 0, np.uint64(1), v)
    levels = []
    while len(a) > 16:
        levels.append(a)
        a = (a[::2] * a[1::2]) % p
    z = np.array([pow(int(x), -1, p) for x in a], dtype=np.uint64)
    for a in reversed(levels):
        u = np.empty_like(a)
        u[::2] = (z * a[1::2]) % p
        u[1::2] = (z * a[::2]) % p
        z = u
    return z

def pivoted_mod(A, p):
    A = A.tolist()
    d = 1
    for k in range(len(A)):
        t = next((t for t in range(k, len(A)) if A[t][k]), None)
        if t is None:
            return 0
        if t != k:
            A[t], A[k] = A[k], A[t]
            d = -d
        u = A[k][k]
        d = d*u % p
        inv = pow(u, -1, p)
        for i in range(k+1, len(A)):
            v = A[i][k]*inv % p
            for j in range(k+1, len(A)):
                A[i][j] = (A[i][j] - v*A[k][j]) % p
    return d

def determinants(values, ix, p):
    A = np.ascontiguousarray(values[ix])
    d = np.ones(A.shape[-1], dtype=np.uint64)
    bad = np.zeros(len(d), dtype=bool)
    for k in range(len(I)):
        pivot = A[k, k]
        d = (d * pivot) % p
        if k+1 == len(I):
            break
        bad |= pivot == 0
        col = (A[k+1:, k] * inverses(pivot, p)) % p
        tile = A[k+1:, k+1:]
        tile[:] = (tile + p*p - col[:, None, :] * A[k, k+1:]) % p
    for t in np.flatnonzero(bad):
        d[t] = pivoted_mod(values[:, t][ix], p)
    return d

for J in targets:
    r = len(I)
    D = sum(I) + sum(J)
    assert len(J) == r and D in (552, 1751)
    N = 1 << D.bit_length()
    K = N//2
    nlo, nhi = min(J), max(I) + max(J)
    fc = [fcoeff(n) for n in range(nlo, nhi+1)]
    ix = np.add.outer(I, J) - nlo
    idx = np.arange(N)
    rev = np.array([int(f"{t:0{N.bit_length()-1}b}"[::-1], 2) for t in idx])
    at_minus_one = direct(J, -1)
    bound = factorial(r) * (1+nhi)**D
    C = [0] * (D//2+1)
    M, count, p = 1, 0, (1 << 31) + 1

    while M <= 2*bound:
        p -= N
        while not isprime(p):
            p -= N
        g = 2
        while True:
            w = pow(g, (p-1)//N, p)
            if pow(w, K, p) == p-1:
                break
            g += 1
        ws = [1]
        for t in range(1, N):
            ws.append(ws[-1]*w % p)
        roots = np.array(ws, dtype=np.uint64)
        x = np.zeros((len(fc), N), dtype=np.uint64)
        for t, c in enumerate(fc):
            x[t, :len(c)] = [v % p for v in c]
        ev = transform(x, roots, rev, p)[:, :K]
        F = np.empty(N, dtype=np.uint64)
        F[:K] = determinants(ev, ix, p)
        F[K] = at_minus_one % p
        t = idx[1:K]
        F[N-t] = (F[t] * roots[(-D*t) % N]) % p
        coeff = (transform(F, roots[(-idx) % N], rev, p) * pow(N, -1, p)) % p
        assert not np.any(coeff[D+1:]) and np.array_equal(coeff[:D+1], coeff[D::-1])
        inv = pow(M, -1, p)
        C = [a + M*(((int(b)-a)*inv) % p) for a, b in zip(C, coeff)]
        M *= p
        count += 1

    C = [a if 2*a < M else a-M for a in C]
    full = C + (C[::-1] if D % 2 else C[-2::-1])
    assert len(full) == D+1 and max(map(abs, full)) <= bound
    assert C[0] == prod(factorial(j) for j in J) * prod(
        v-u for t, v in enumerate(J) for u in J[:t])
    assert sum(full) == direct(J, 1)
    assert sum(a << k for k, a in enumerate(full)) == direct(J, 2)
    neg = [k for k, a in enumerate(C) if a < 0]
    print(dict(J=J, D=D, primes=count, modulus_bits=M.bit_length(),
               twice_bound_bits=(2*bound).bit_length(), half_count=len(C),
               full_positive=sum(a > 0 for a in full), negative_half_indices=neg,
               strict_rise_steps=sum(a < b for a, b in zip(C, C[1:])),
               midpoint_bits=abs(C[-1]).bit_length(),
               midpoint_mod_1000000007=C[-1] % 1000000007,
               half_sha256=sha256("\n".join(map(str, C)).encode("ascii")).hexdigest()),
          flush=True)
    for k in neg:
        print("candidate", I, J, k, C[k], flush=True)
```
