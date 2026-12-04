```python
from itertools import product
from collections import Counter
import numpy as np

q = 4
rng = np.random.default_rng(413)

def arrays(p):
    rows = list(product(range(p + 1 - q, p + 2), repeat=p))
    return np.asarray(rows, dtype=np.int16).reshape(len(rows), p)

def blue(k, s, C, D, vertices):
    n = (k - 1) * q + s
    b, p = C.shape
    h = D.shape[1]
    G = np.zeros((b, len(vertices), len(vertices)), dtype=bool)
    for u, i in enumerate(vertices):
        for v in range(u + 1, len(vertices)):
            j = vertices[v]
            if j <= p or i > n - h:
                edge = True
            elif i <= p and j > n - h:
                edge = C[:, i - 1] + D[:, n - j] <= s + 1
            elif i <= p:
                edge = j < q + C[:, i - 1]
            elif j > n - h:
                edge = i > n + 1 - q - D[:, n - j]
            else:
                edge = j - i < q
            G[:, u, v] = edge
    return G

def ap_score(G):
    b, n, _ = G.shape
    L = np.ones((b, n), dtype=np.int16)
    R = L.copy()
    best = L[:, -1].copy()
    for gap in range(1, n):
        E = G.diagonal(offset=gap, axis1=1, axis2=2)
        left, right = L[:, :-1], R[:, 1:]
        L, R = (np.maximum(left, E * (1 + right)),
                np.maximum(right, E * (1 + left)))
        best = np.maximum(best, L[:, -1])
    return best

def cycle_free(s, C, D):
    b, p = C.shape
    h = D.shape[1]
    cmin = C.min(axis=1, initial=p + 1)
    dmin = D.min(axis=1, initial=h + 1)
    return (p + 1 + dmin > s + 1) & (h + 1 + cmin > s + 1)

def direct_red_check(G, k, s, c, d, expected_free):
    n = len(G)
    p, h = len(c), len(d)
    forward = [sum(1 << j for j in range(i + 1, n) if not G[i, j])
               for i in range(n)]
    found = False
    for i in range(n):
        reach = 1 << i
        for _ in range(k - 1):
            nxt = 0
            while reach:
                bit = reach & -reach
                nxt |= forward[bit.bit_length() - 1]
                reach ^= bit
            reach = nxt
        found |= bool(reach & forward[i])
        if i < p:
            for depth in range(h):
                assert bool(reach & (1 << (n - 1 - depth))) == (
                    c[i] + d[depth] <= s + 1)
    assert (not found) == expected_free

for s in (1, 2):
    hist = Counter()
    best, argbest = 100, None
    checked = sampled = 0
    for p, h in product(range(q + 1), repeat=2):
        A, Z = arrays(p), arrays(h)
        total = len(A) * len(Z)
        checked += total
        ids = rng.choice(total, size=min(12, total), replace=False)
        Cs, Ds = A[ids // len(Z)], Z[ids % len(Z)]
        valid = cycle_free(s, Cs, Ds)
        previous = None
        for k in (7, 8, 11):
            n = (k - 1) * q + s
            V = list(range(1, n + 1))
            W = V[:p + q] + V[n - h - q:]
            assert W[p + q] - W[p + q - 1] > q
            full = blue(k, s, Cs, Ds, V)
            score = ap_score(full)
            compressed = np.maximum(q, ap_score(blue(k, s, Cs, Ds, W)))
            assert np.array_equal(score, compressed)
            assert previous is None or np.array_equal(score, previous)
            previous = score
            for g, c, d, ok in zip(full, Cs, Ds, valid):
                direct_red_check(g, k, s, c, d, ok)
                sampled += 1
        k = 7
        n = (k - 1) * q + s
        for lo in range(0, total, 2048):
            ids = np.arange(lo, min(lo + 2048, total))
            C, D = A[ids // len(Z)], Z[ids % len(Z)]
            keep = cycle_free(s, C, D)
            C, D = C[keep], D[keep]
            if not len(C):
                continue
            P = ap_score(blue(k, s, C, D, list(range(1, n + 1))))
            hist.update(dict(zip(*[x.tolist() for x in np.unique(P, return_counts=True)])))
            a = int(P.argmin())
            if int(P[a]) < best:
                best = int(P[a])
                argbest = (p, h, C[a].tolist(), D[a].tolist())
    print(dict(q=q, s=s, k=7, N=6*q+s, threshold_pairs=checked,
               red_cycle_free=sum(hist.values()), exact_P_histogram=dict(sorted(hist.items())),
               avoiding=sum(v for t, v in hist.items() if t <= q),
               minimum_P=best, minimizer=argbest,
               direct_checks_across_k_7_8_11=sampled), flush=True)
```
