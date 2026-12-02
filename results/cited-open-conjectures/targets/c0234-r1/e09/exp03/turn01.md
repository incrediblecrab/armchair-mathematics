```python
import math
import numpy as np

P = 11
inv = np.array([0] + [pow(x, -1, P) for x in range(1, P)], dtype=np.int16)

def path(g):
    u = np.zeros((len(g), 7), dtype=np.int16)
    u[:, 0] = 1
    v = u
    for w in g.T:
        s = v.copy()
        s[:, 1:] = (v[:, 1:] + w[:, None] * u[:, :-1]) % P
        u, v = v, s
    return v

def system(g):
    Q, L, R, I = map(path, (g, g[:, :-1], g[:, 1:], g[:, 1:-1]))
    A = np.zeros((len(g), 6, 7), dtype=np.int16)
    # Columns: b+c, a, d, ac, ad, bd, RHS. Rows: coefficients of t^1,...,t^6.
    A[:, :, 0], A[:, :, 1], A[:, :, 2] = Q[:, :6], L[:, :6], R[:, :6]
    A[:, 1:, 3], A[:, 1:, 4], A[:, 1:, 5] = L[:, :5], I[:, :5], R[:, :5]
    A[:, :, 6] = -Q[:, 1:] % P
    return A

def reduce_systems(A):
    U = A.copy()
    rank = np.zeros(len(U), dtype=np.intp)
    rows = np.arange(6)[None, :]
    for j in range(6):
        possible = (rows >= rank[:, None]) & (U[:, :, j] != 0)
        i = np.flatnonzero(possible.any(axis=1))
        if not len(i):
            continue
        r, s = rank[i], possible[i].argmax(axis=1)
        U[i, r], U[i, s] = U[i, s].copy(), U[i, r].copy()
        pivot = U[i, r] * inv[U[i, r, j]][:, None] % P
        U[i, r] = pivot
        factor = U[i, :, j].copy()
        factor[np.arange(len(i)), r] = 0
        U[i] = (U[i] - factor[:, :, None] * pivot[:, None, :]) % P
        rank[i] += 1
    consistent = ((rows < rank[:, None]) | (U[:, :, 6] == 0)).all(axis=1)
    return U, rank, consistent

def audit(row):
    f = list(map(int, row))
    M = [0] * 7
    for mask in range(1 << 12):
        if mask & ((mask << 1) | (mask >> 11)):
            continue
        j = mask.bit_count()
        M[j] = (M[j] + math.prod(f[i] for i in range(12) if mask >> i & 1)) % P
    assert M == [1, 0, 0, 0, 0, 0, 0], (f, M)

    h = [1]
    for w in f[:-1]:
        h.append(pow(w * h[-1], -1, P))
    assert f[-1] * h[-1] * h[0] % P == P - 1
    word = h + [-x % P for x in h]

    L, R = [0] * 21, [0] * 21
    V = []
    for j, x in enumerate(word):
        C, D = (L, R) if j % 2 == 0 else (R, L)
        C[0] = (C[0] + x) % P
        for i in range(2, 21):
            rhs = R[0] * L[i-2] if i % 4 in (2, 3) else L[0] * R[i-2]
            C[i] = (rhs - D[i]) % P
            if i == 2 and j % 2 == 0:
                L[1] = L[2]
        V.append((j % 2, tuple(C)))

    residuals = []
    for j in range(24):
        (_, l), (_, r) = sorted((V[j-1], V[j]))
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, 21):
            rhs = r[0] * l[i-2] if i % 4 in (2, 3) else l[0] * r[i-2]
            residuals.append((l[i] + r[i] - rhs) % P)
    assert L == R == [0] * 21 and len(set(V)) == 24 and not any(residuals)
    print("witness f:", f, "M:", M, "\nh:", h, "\nword:", word,
          "\nends: both zero; distinct vertices:", len(set(V)),
          "zero incidence residuals:", residuals.count(0), flush=True)

def search():
    witnessed = False
    totals = [0] * 6
    print("columns: blocks, full_rank, singular_consistent, nonzero_completions,"
          " global_min_completions, global_min_from_singular", flush=True)
    for m in range(1, 11):
        base = 11 - m
        count = [0] * 6
        for start in range(0, base**6, 8192):
            v = np.arange(start, min(start + 8192, base**6), dtype=np.int32)
            g = np.ones((len(v), 8), dtype=np.int16)
            g[:, 1] = m
            ratios = np.empty((len(v), 6), dtype=np.int16)
            for j in reversed(range(6)):
                ratios[:, j] = m + v % base
                v = v // base
            for j in range(6):
                g[:, j+2] = g[:, j+1] * ratios[:, j] % P

            def record(i, a, b, c, d, singular):
                nonlocal witnessed
                if not len(i):
                    return
                F = np.empty((len(i), 12), dtype=np.int16)
                F[:, 0], F[:, 1], F[:, 2], F[:, 3] = a, b, c, d
                F[:, 4:] = g[i]
                F = F[(F[:, :4] != 0).all(axis=1)]
                count[3] += len(F)
                F = F[((np.roll(F, -1, axis=1) * inv[F] % P) >= m).all(axis=1)]
                count[4] += len(F)
                if singular:
                    count[5] += len(F)
                if len(F) and not witnessed:
                    audit(F[0])
                    witnessed = True

            A = system(g)
            U, rank, consistent = reduce_systems(A)
            i = np.flatnonzero(rank == 6)
            count[0] += len(g)
            count[1] += len(i)
            S, a, d, ac, ad, bd = U[i, :, 6].T
            b, c = bd * inv[d] % P, ac * inv[a] % P
            ok = (ad == a*d % P) & (S == (b+c) % P)
            record(i[ok], a[ok], b[ok], c[ok], d[ok], False)

            i = np.flatnonzero((rank < 6) & consistent)
            count[2] += len(i)
            if not len(i):
                continue
            H = A[i]
            rows = np.arange(len(i))
            for a in range(1, P):
                for d in range(1, P):
                    S = (H[:, 0, 6] - a - d) % P
                    # Substitute c=S-b; the remaining equations are const+slope*b=0.
                    const = ((H[:, :, 0] + a*H[:, :, 3]) * S[:, None]
                             + a*H[:, :, 1] + d*H[:, :, 2]
                             + a*d*H[:, :, 4] - H[:, :, 6]) % P
                    slope = (d*H[:, :, 5] - a*H[:, :, 3]) % P
                    j = (slope != 0).argmax(axis=1)
                    t = slope[rows, j]
                    b = -const[rows, j] * inv[t] % P
                    fits = ((const + slope*b[:, None]) % P == 0).all(axis=1)
                    ok = fits & (t != 0)
                    record(i[ok], a, b[ok], (S[ok]-b[ok]) % P, d, True)
                    free = fits & (t == 0)
                    if free.any():
                        for b0 in range(1, P):
                            record(i[free], a, b0, (S[free]-b0) % P, d, True)
        print("minimum", m, count, flush=True)
        totals = [x+y for x, y in zip(totals, count)]
    assert totals[0] == 1978405
    print("totals:", totals, "verified witness:", witnessed)

search()
```
