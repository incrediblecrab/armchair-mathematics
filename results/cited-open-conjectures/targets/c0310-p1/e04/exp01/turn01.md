```python
from itertools import permutations, combinations
from math import factorial, prod
import numpy as np
from sympy import isprime

U = (4, 5, 6, 8, 9, 10)
J = [tuple(j for j in range(16) if j not in (u, u+1, 21-2*u)) for u in U]
r, D, N = 13, 800, 1024
assert all(len(js) == r and sum(range(r)) + sum(48+j for j in js) == D for js in J)
bound = factorial(r) * 76**D
idx = np.add.outer(np.arange(r), np.arange(16))
rev = np.array([int(f"{i:010b}"[::-1], 2) for i in range(N)])
ns1 = np.arange(49, 77, dtype=np.int64)[:, None]

def extraction_plan(basis):
    free = [j for j in range(16) if j not in basis]
    plans = []
    for js in J:
        pos = [t for t, j in enumerate(js) if j in basis]
        rows = [basis.index(js[t]) for t in pos]
        missing = [i for i in range(r) if i not in rows]
        extras = [free.index(j) for j in js if j in free]
        terms = []
        for perm in permutations(extras):
            inv = sum(a > b for a, b in combinations(perm, 2))
            sign = (-1)**((sum(pos) + sum(rows) + inv) % 2)
            terms.append((sign, list(zip(missing, perm))))
        plans.append(terms)
    return free, plans

def extract(R, delta, plans, p):
    out = []
    for terms in plans:
        total = 0
        for sign, pairs in terms:
            v = 1
            for i, j in pairs:
                v = v * R[i][j] % p
            total += sign * v
        out.append(delta * (total % p) % p)
    return out

_, fastplan = extraction_plan(list(range(r)))

def pivoted_node(f, p):
    A = [[int(f[i+j]) for j in range(16)] for i in range(r)]
    basis, delta = [], 1
    for j in range(16):
        k = len(basis)
        t = next((t for t in range(k, r) if A[t][j]), None)
        if t is None:
            continue
        if t != k:
            A[t], A[k] = A[k], A[t]
            delta = -delta
        z = A[k][j]
        delta = delta*z % p
        inv = pow(z, -1, p)
        A[k] = [v*inv % p for v in A[k]]
        for i in range(r):
            if i != k and A[i][j]:
                z = A[i][j]
                A[i] = [(v-z*w) % p for v, w in zip(A[i], A[k])]
        basis.append(j)
        if len(basis) == r:
            break
    if len(basis) < r:
        return [0]*len(U)
    free, plans = extraction_plan(basis)
    return extract([[row[j] for j in free] for row in A], delta, plans, p)

def residues(p):
    for g in range(2, p):
        w = pow(g, (p-1)//N, p)
        if pow(w, N//2, p) != 1:
            break
    grid = np.array([pow(w, i, p) for i in range(N)], dtype=np.int64)
    f = np.ones((28, N), dtype=np.int64)
    for h in range(1, 76):
        s = max(0, h-48)
        f[s:] = f[s:] * ((ns1[s:] + h*(grid-1)) % p) % p

    A = f[idx]
    delta = np.ones(N, dtype=np.int64)
    bad = np.zeros(N, dtype=bool)
    for k in range(r):
        z = A[k, k]
        bad |= z == 0
        delta = delta*z % p
        inv = np.fromiter((pow(int(v), -1, p) if v else 0 for v in z),
                          dtype=np.int64, count=N)
        row = A[k, k+1:] * inv % p
        A[:, k+1:] = (A[:, k+1:] - A[:, k:k+1]*row) % p
        A[k, k+1:] = row
    values = np.stack(extract(A[:, r:], delta, fastplan, p))
    for node in np.flatnonzero(bad):
        values[:, node] = pivoted_node(f[:, node], p)

    a = values[:, rev].copy(order="C")
    iw = grid[(-np.arange(N)) % N]
    for s in range(1, 11):
        length, half = 1 << s, 1 << (s-1)
        v = a.reshape(len(U), -1, length)
        lo = v[:, :, :half].copy()
        hi = v[:, :, half:] * iw[:N//2:N//length] % p
        v[:, :, :half] = (lo + hi) % p
        v[:, :, half:] = (lo - hi) % p
    a = a * pow(N, -1, p) % p
    assert not np.any(a[:, D+1:])
    assert np.array_equal(a[:, :D+1], a[:, D::-1])
    return a[:, :D//2+1], int(bad.sum())

M, primes, retries = 1, [], 0
crt = [[0]*(D//2+1) for _ in U]
p = ((2**31-2)//N)*N + 1
while M <= 2*bound:
    if isprime(p):
        a, retry = residues(p)
        inv = pow(M, -1, p)
        for t, rr in enumerate(a.tolist()):
            crt[t] = [x + M*(((v-x)*inv) % p) for x, v in zip(crt[t], rr)]
        M *= p
        primes.append(p)
        retries += retry
    p -= N

def integer_det(A):
    last, sign = 1, 1
    for k in range(r-1):
        t = next((i for i in range(k, r) if A[i][k]), None)
        if t is None:
            return 0
        if t != k:
            A[t], A[k] = A[k], A[t]
            sign = -sign
        z = A[k][k]
        for i in range(k+1, r):
            v = A[i][k]
            for j in range(k+1, r):
                A[i][j], rem = divmod(z*A[i][j] - v*A[k][j], last)
                assert rem == 0
        last = z
    return sign*A[-1][-1]

print("primes, first, last, CRT bits, twice-bound bits, pivot retries:",
      len(primes), primes[0], primes[-1], M.bit_length(), (2*bound).bit_length(), retries)
for u, js, residues_u in zip(U, J, crt):
    half = [x if 2*x < M else x-M for x in residues_u]
    coeff = half + half[-2::-1]
    cols = tuple(48+j for j in js)
    assert max(map(abs, coeff)) <= bound
    assert coeff[0] == prod(factorial(j) for j in cols)*prod(b-a for a,b in combinations(cols, 2))
    for q in (1, 2):
        f = {n: prod(n+1-h+h*q for h in range(1, n+1)) for n in range(48, 76)}
        assert sum(c*q**k for k,c in enumerate(coeff)) == integer_det(
            [[f[i+j] for j in cols] for i in range(r)])
    neg = [k for k,c in enumerate(half) if c < 0]
    print("u", u, "positive/zero/negative (full)",
          (sum(c > 0 for c in coeff), coeff.count(0), sum(c < 0 for c in coeff)),
          "strict rises to midpoint", sum(a < b for a,b in zip(half, half[1:])),
          "midpoint mod 1000000007", half[-1] % 1000000007)
    if neg:
        k = neg[0]
        print("candidate:", u, cols, k, half[k])
```
