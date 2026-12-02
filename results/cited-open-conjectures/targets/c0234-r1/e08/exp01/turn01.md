```python
import math
import time
import numpy as np

def search(q, seconds=100):
    n, r, k = 11, 5, 18
    def add(x, y):
        if q == 7:
            return (x + y) % 7
        return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)
    def mul(x, y):
        if q == 7:
            return x * y % 7
        a, b, c, d = x % 3, x // 3, y % 3, y // 3
        return (a*c - b*d) % 3 + 3*((a*d + b*c) % 3)  # omega^2 = -1
    neg = [next(y for y in range(q) if add(x, y) == 0) for x in range(q)]
    inv = [None] + [next(y for y in range(1, q) if mul(x, y) == 1)
                    for x in range(1, q)]
    def sub(x, y):
        return add(x, neg[y])
    S = np.array([[sub(x, y) for y in range(q)] for x in range(q)], dtype=np.uint8)
    M = np.array([[mul(x, y) for y in range(q)] for x in range(q)], dtype=np.uint8)

    def trim(f):
        while f and f[-1] == 0:
            f.pop()
        return f
    def axz(f, h, g):
        out = f[:] + [0]*max(0, len(g)+1-len(f))
        for i, x in enumerate(g, 1):
            out[i] = add(out[i], mul(h, x))
        return trim(out)
    def entry(offset, coeffs, constant=0):
        out = [0]*(offset + 2*len(coeffs))
        out[0] = constant
        for i, a in enumerate(coeffs):
            out[offset+2*i] = a
        return trim(out)
    def peel(T):
        P = [[f[:] for f in row] for row in T]
        word = []
        for j in range(2*n):
            i = j % 2
            f, g = P[i][0], P[1-i][0]
            if len(f) != 2*n-j+1 or len(g) != 2*n-j:
                return None
            h = mul(f[-1], inv[g[-1]])
            word.append(h)
            P[i] = [axz(a, neg[h], b) for a, b in zip(P[i], P[1-i])]
        return word if P == [[[1], []], [[], [1]]] else None

    def replay(word, T):
        L, R = [0]*(k+1), [0]*(k+1)
        P = [[[1], []], [[], [1]]]
        vertices, residuals, chain_checks = [], 0, 0
        for j, h in enumerate(word):
            t = j % 2
            X = (L, R)[t]
            X[0] = add(X[0], h)
            for i in range(2, k+1):
                rhs = mul(R[0], L[i-2]) if i % 4 >= 2 else mul(L[0], R[i-2])
                X[i] = sub(rhs, (R, L)[t][i])
                if t == 0 and i == 2:
                    L[1] = L[2]
            assert L[1] == L[2] and R[1] == 0 and h != 0
            for i in range(2, k+1):
                rhs = mul(R[0], L[i-2]) if i % 4 >= 2 else mul(L[0], R[i-2])
                assert sub(add(L[i], R[i]), rhs) == 0
                residuals += 1
            vertices.append((t, tuple(X)))
            for row in P:  # chronological product U(h1)L(h2)...
                row[1-t] = axz(row[1-t], h, row[t])
            for d in range(1, n):
                chain_a = (L if d % 2 else R)[2*d-2]
                chain_b = R[0] if d == 1 else (R if d % 2 else L)[2*d-3]
                for actual, f in ((chain_a, P[0][d%2]), (chain_b, P[1][1-d%2])):
                    assert actual == (f[d] if d < len(f) else 0)
                    chain_checks += 1
        assert P == T and not any(L+R) and len(set(vertices)) == 2*n
        return residuals, chain_checks, len(set(vertices))

    ids = np.arange(q**r)
    Bs = np.array([(ids // q**i) % q for i in range(r)], dtype=np.uint8)
    total = (q-1)**2 * q**(r-1)
    step = 7919
    assert math.gcd(step, total) == 1
    tried_B = 0
    start = time.monotonic()
    for j in range(total):
        ix = (2026 + step*j) % total
        c, ix = 1 + ix % (q-1), ix // (q-1)
        top, ix = 1 + ix % (q-1), ix // (q-1)
        D = [(ix // q**i) % q for i in range(r-1)] + [top]
        A = [neg[x] for x in D] + [c]
        F = [c] + [0]*(2*r)
        for i, a in enumerate(A):
            for m, d in enumerate(D):
                F[1+i+m] = add(F[1+i+m], mul(a, d))
        # Simultaneous monic long division, including nonsquarefree B.
        W = np.broadcast_to(np.array(F, dtype=np.uint8)[:, None],
                            (2*r+1, q**r)).copy()
        for d in range(2*r, r-1, -1):
            for i in range(r):
                v = W[d-r+i]
                v[:] = S[v, M[W[d], Bs[i]]]
        for b in np.flatnonzero(~W[:r].any(axis=0)):
            tried_B += 1
            B, C = Bs[:, b].tolist() + [1], W[r:, b].tolist()
            T = [[entry(2*r+2, A, 1), entry(n, B)],
                 [entry(n, C), entry(2*r+2, D, 1)]]
            word = peel(T)
            if word is not None:
                checks = replay(word, T)
                print("WITNESS", (k, q), "pairs tested", j+1, "divisors peeled", tried_B,
                      "\nc,D,B,C (ascending):", c, D, B, C, "\nword:", word,
                      "\nzero (1) residuals, chain checks, distinct vertices:", checks,
                      flush=True)
                return
        if time.monotonic() - start > seconds:
            print("PARTIAL", (k, q), j+1, "/", total, "pairs;", tried_B, "divisors", flush=True)
            return
    print("EXHAUSTED", (k, q), total, "pairs;", tried_B, "divisors", flush=True)

for q in (7, 9):
    search(q)
```
