```python
from itertools import combinations, product, batched
from math import comb
import numpy as np

# Codes 0,1,2,3 mean 0,1,omega,omega+1; addition is XOR.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
sq = (0,1,3,2)  # also inversion on nonzero elements
conj = np.array(sq, dtype=np.uint8)

def path(edges):
    # Bit d of each plane encodes one component of the coefficient of z^d.
    N = edges.shape[1]
    u = np.ones(N, dtype=np.uint64)
    v = np.zeros_like(u)
    x, y = u << 1, v  # previous two continuants: 1 and z
    for c in edges:
        uv = u ^ v
        lo = np.where(c == 1, u, np.where(c == 2, v, uv))
        hi = np.where(c == 1, v, np.where(c == 2, uv, u))
        u, v, x, y = x, y, (x << 1) ^ lo, (y << 1) ^ hi
    return x, y

def hits(half):
    # The 36 non-closing edges; the closing edge has weight 1.
    edges = np.ascontiguousarray(
        np.concatenate((half, conj[half[:, ::-1]]), axis=1).T)
    x, y = path(edges)
    u, v = path(edges[1:-1])
    assert np.all(y == v), "reflected trace has a coefficient outside F2"
    return np.flatnonzero((x ^ u) == np.uint64(1 << 37))

def certificate(a):
    c = a + [sq[t] for t in reversed(a)] + [1]
    w = [1]
    for t in c[:-1]:
        w.append(sq[M[t][w[-1]]])
    h = sq[M[c[-1]][M[w[-1]][w[0]]]]
    increments = w + [M[t][h if j % 2 == 0 else sq[h]]
                      for j, t in enumerate(w)]

    L = R = (0,) * 71
    left, right = [L], [R]
    for j, t in enumerate(increments):
        if j % 2 == 0:
            b = [L[0] ^ t] + [0] * 70
            for i in range(2, 71):
                rhs = M[R[0]][b[i-2]] if i % 4 >= 2 else M[b[0]][R[i-2]]
                b[i] = R[i] ^ rhs
                if i == 2:
                    b[1] = b[2]
            L = tuple(b)
            left.append(L)
        else:
            b = [R[0] ^ t] + [0] * 70
            for i in range(2, 71):
                rhs = M[b[0]][L[i-2]] if i % 4 >= 2 else M[L[0]][b[i-2]]
                b[i] = L[i] ^ rhs
            R = tuple(b)
            right.append(R)

    results = []
    for k in (70, 69):
        ls = [p[:k+1] for p in left]
        rs = [p[:k+1] for p in right]
        closed = ls[-1] == ls[0] and rs[-1] == rs[0]
        distinct = len(set(ls[:-1])), len(set(rs[:-1]))
        assert all(p[1] == p[2] for p in ls) and all(p[1] == 0 for p in rs)
        bad = 0
        for j in range(37):
            r = rs[j]
            for l in (ls[j], ls[(j+1) % 37]):
                for i in range(2, k+1):
                    rhs = M[r[0]][l[i-2]] if i % 4 >= 2 else M[l[0]][r[i-2]]
                    bad += (l[i] ^ r[i]) != rhs
        assert closed and distinct == (37,37) and bad == 0
        results.append((k, closed, distinct, bad, 74*(k-1)))
    return h, ''.join(map(str, increments)), results

found = False
for s in range(1, 19, 2):
    assignments = np.array([(2,) + tail for tail in product((2,3), repeat=s-1)],
                           dtype=np.uint8)
    tested = count = 0
    for supports in batched(combinations(range(18), s), max(1, 8192//len(assignments))):
        A = np.ones((len(supports), len(assignments), 18), dtype=np.uint8)
        for j, pos in enumerate(supports):
            A[j][:, pos] = assignments
        half = A.reshape(-1, 18)
        tested += len(half)
        for idx in hits(half):
            a = half[idx].tolist()
            h, inc, checks = certificate(a)
            if count == 0:
                print("support", s, "half", ''.join(map(str, a)), "h", h,
                      "increments", inc, "checks(k,closed,distinct,bad,total)", checks,
                      flush=True)
            count += 1
        if s > 5 and count:
            break
    exhaustive = tested == comb(18, s) * 2**(s-1)
    assert s > 5 or exhaustive
    print("support", s, "representatives", tested, "verified hits", count,
          "exhaustive", exhaustive, flush=True)
    found |= count > 0
    if s >= 5 and found:
        break
```
