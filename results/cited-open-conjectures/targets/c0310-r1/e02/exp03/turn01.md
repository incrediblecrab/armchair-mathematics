```python
from math import factorial, prod
from time import monotonic
import numpy as np
from sympy import isprime

def moment(n):
    c = [1]
    for h in range(1, n + 1):
        a = n + 1 - h
        c = [a*x + h*y for x, y in zip(c + [0], [0] + c)]
    return c

def root_powers(p, N):
    g = 2
    while True:
        w = pow(g, (p - 1)//N, p)
        if pow(w, N//2, p) == p - 1:
            break
        g += 1
    R = np.empty(N, dtype=np.int64)
    R[0] = 1
    m = 1
    while m < N:
        R[m:2*m] = R[:m] * w % p
        w = w*w % p
        m *= 2
    return R

def evaluate(polys, rev, R, p):
    N = len(R)
    V = np.zeros((len(polys), N), dtype=np.int64)
    for i, c in enumerate(polys):
        V[i, rev[:len(c)]] = [u % p for u in c]
    m = 2
    while m <= N:
        B = V.reshape(len(polys), -1, m)
        L, H = B[:, :, :m//2], B[:, :, m//2:]
        a = L.copy()
        b = H * R[:N//2:N//m] % p
        L[:] = (a + b) % p
        H[:] = (a - b) % p
        m *= 2
    return V

def inverses(a, p):
    levels = [np.where(a == 0, 1, a)]
    while len(levels[-1]) > 1:
        v = levels[-1]
        levels.append(v[::2] * v[1::2] % p)
    inv = np.array([pow(int(levels[-1][0]), -1, p)], dtype=np.int64)
    for v in reversed(levels[:-1]):
        u = np.empty_like(v)
        u[::2] = inv * v[1::2] % p
        u[1::2] = inv * v[::2] % p
        inv = u
    return inv

def determinants(A, p):
    r, _, N = A.shape
    d = np.ones(N, dtype=np.int64)
    for i in range(r):
        for j in range(i + 1, r):
            swap = (A[i, i] == 0) & (A[j, i] != 0)
            if np.any(swap):
                A[i][:, swap], A[j][:, swap] = A[j][:, swap], A[i][:, swap]
                d[swap] = -d[swap]
        pivot = A[i, i]
        d = d * pivot % p
        if i + 1 < r:
            f = A[i+1:, i] * inverses(pivot, p) % p
            B = A[i+1:, i+1:]
            B[:] = (B - f[:, None, :] * A[i, i+1:]) % p
    return d

def search(r):
    s = r*r
    I = list(range(r))
    J = [s + j for j in range(r + 1) if j != r//2]
    S = sum(I) + sum(J)
    k, N = S//2, 1 << S.bit_length()
    top = I[-1] + J[-1]
    bound = factorial(r) * (1 + top)**S
    edge = prod(factorial(j) for j in J) * prod(
        y - x for i, y in enumerate(J) for x in J[:i])
    diag_edge = prod(factorial(i+j) for i, j in zip(I, J))
    polys = [moment(n) for n in range(s, top + 1)]
    idx = np.add.outer(I, J) - s
    ix = np.arange(N, dtype=np.int64)
    rev = np.zeros(N, dtype=np.int64)
    for h in range(N.bit_length() - 1):
        rev = 2*rev + ((ix >> h) & 1)

    Q, residues, count = 1, [0, 0, 0], 0
    p = (1 << 30) + 1
    while Q <= 2*bound:
        p -= N
        while not isprime(p):
            p -= N
        R = root_powers(p, N)
        V = evaluate(polys, rev, R, p)
        assert all(int(V[n-s, 0]) == pow(n+1, n, p) for n in range(s, top+1))
        diag = np.ones(N, dtype=np.int64)
        for u in idx.diagonal():
            diag = diag * V[u] % p
        D = determinants(V[idx], p)
        w = R[(-k*ix) % N]
        invN = pow(N, -1, p)
        vals = [int(D.sum()), int((D*w % p).sum()), int((diag*w % p).sum())]
        vals = [v*invN % p for v in vals]
        assert vals[0] == edge % p
        invQ = pow(Q % p, -1, p)
        residues = [x + Q*((v-x)*invQ % p) for x, v in zip(residues, vals)]
        Q *= p
        count += 1

    e, d, H = [x if 2*x <= Q else x-Q for x in residues]
    assert e == edge and H > 0 and max(abs(e), abs(d), H) <= bound
    print("r,s,S,k,N,primes,CRT_bits =", (r, s, S, k, N, count, Q.bit_length()))
    if d <= 0 or r == 6:
        print("I,J,central_coefficient =", I, J, d)
    print("central_sign, digits, abs_mod_1000000007 =",
          ((d > 0) - (d < 0), len(str(abs(d))), abs(d) % 1000000007))
    if d > 0:
        print("floor_log2(diagonal_coefficient / determinant_coefficient), edge then center =",
              ((diag_edge//e).bit_length()-1, (H//d).bit_length()-1))
    return d

start = monotonic()
for r in range(6, 13):
    t = monotonic()
    d = search(r)
    elapsed = monotonic() - t
    print("rank_seconds =", round(elapsed, 2), flush=True)
    if d < 0 or monotonic() - start + 4*elapsed > 265:
        break
```
