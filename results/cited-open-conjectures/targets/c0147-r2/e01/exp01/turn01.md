```python
from collections import Counter, defaultdict
import numpy as np

def partitions(n, cap, rows):
    if n == 0:
        yield ()
    elif rows:
        for x in range(min(n, cap), 0, -1):
            for tail in partitions(n-x, x, rows-1):
                yield (x,) + tail

def dominates(a, b):
    return all(sum(a[:i]) >= sum(b[:i])
               for i in range(1, max(len(a), len(b))+1))

def lr_pairs(a):
    # Every principal shape has at most three rows, so both LR factors do too.
    def inners(i, cap, prefix):
        if i == len(a):
            yield prefix
        else:
            for x in range(1 + (min(a[i], cap) if i < 3 else 0)):
                yield from inners(i+1, x, prefix+(x,))

    ans = Counter()
    h = min(3, len(a))
    for padded in inners(0, a[0], ()):
        u = tuple(x for x in padded if x)
        cells = [(i, j) for i in range(len(a))
                 for j in range(a[i]-1, padded[i]-1, -1)]
        board = [[0]*r for r in a]
        count = [0]*h

        def fill(pos):
            if pos == len(cells):
                ans[u, tuple(x for x in count if x)] += 1
                return
            i, j = cells[pos]
            low = board[i-1][j]+1 if i else 1
            high = min(i+1, h, board[i][j+1] if j+1 < a[i] else h)
            for x in range(low, high+1):
                if x > 1 and count[x-2] == count[x-1]:
                    continue
                board[i][j] = x
                count[x-1] += 1
                fill(pos+1)
                count[x-1] -= 1

        fill(0)
    return ans

def qproduct(lengths):
    p = np.array([1], dtype=object)
    for r in lengths:
        p = np.convolve(p, np.ones(r, dtype=object))
    return p

def normalization(a):
    return qproduct(r-j + 2*(1+sum(s >= j for s in a[i+1:]))
                    for i, r in enumerate(a) for j in range(1, r+1))

for N in (9, 13, 17):
    mu, n = (N, 3, 2), N+5
    shapes = list(partitions(n, n, 4))
    T = [a for a in shapes if dominates(a, mu)]
    target = [a for a in shapes if dominates(mu, a) and 2*a[0]-N in (1, 3)]
    control = [a for a in shapes if 2*a[0] < N]
    A = T + target + control
    m = len(T)
    assert max(map(len, T)) == 3 and len(set(A)) == len(A)

    dec = {a: lr_pairs(a) for a in T}
    postings = defaultdict(list)
    for j, b in enumerate(T):
        for uv, multiplicity in dec[b].items():
            postings[uv].append((j, multiplicity))

    B = np.zeros((n+1, len(A), m), dtype=object)
    for i, a in enumerate(A):
        pairs = dec[a] if a in dec else lr_pairs(a)
        for uv, multiplicity in pairs.items():
            r = sum(uv[1])
            for j, other in postings.get(uv, ()):
                B[r, i, j] += multiplicity * other

    H = B[:, :m, :]
    assert np.array_equal(H[0], np.eye(m, dtype=object))
    assert np.array_equal(H, H.transpose(0, 2, 1))
    assert np.array_equal(B, B[::-1])
    assert not np.any(B[:, m+len(target):, :])

    # Independent one-row control: [n]_q! s_a(1,q).
    row = T.index((n,))
    factorial = qproduct(range(1, n+1))
    row_factor = normalization((n,))
    for i, a in enumerate(A):
        principal = np.zeros(n+1, dtype=object)
        if len(a) <= 2:
            principal[sum(a[1:]):a[0]+1] = 1
        assert np.array_equal(
            np.convolve(row_factor, B[:, i, row]),
            np.convolve(B[:, row, row], np.convolve(factorial, principal)))

    G = normalization(mu)
    D = len(G)-1
    # det(H) has degree <= n*m and constant term 1. The numerator of
    # G B[a,T] H^{-1} e_mu has degree <= D+n*m by the adjugate formula.
    # Thus agreement with a degree-D polynomial through K proves equality.
    K = D+n*m
    U = np.zeros((K+1, m), dtype=object)
    U[:D+1, T.index(mu)] = G
    for d in range(K+1):
        for r in range(1, min(d, n)+1):
            U[d] -= H[r] @ U[d-r]
    F = np.zeros((K+1, len(A)), dtype=object)
    for r in range(n+1):
        F[r:] += U[:K+1-r] @ B[r].T

    rhs = np.zeros((K+1, m), dtype=object)
    rhs[:D+1, T.index(mu)] = G
    assert np.array_equal(F[:, :m], rhs)
    assert not np.any(F[:, m+len(target):])
    certified = not np.any(F[D+1:])
    print("N", N, "principal size", m, "D", D, "verified through", K,
          "full polynomials certified", certified,
          "reciprocal", np.array_equal(F[:D+1], F[D::-1]),
          "exterior zero controls", len(control))

    for strip in (1, 3):
        group = [a for a in target if 2*a[0]-N == strip]
        nonzero, starts, gaps, negative, positive64 = [], [], [], [], 0
        for a in group:
            f = F[:, A.index(a)]
            support = [d for d, c in enumerate(f) if c]
            if support:
                nonzero.append(a)
                starts.append(support[0])
                if len(support) != support[-1]-support[0]+1:
                    gaps.append(a)
            if sum(a[:2]) < N:
                assert not support
            positive64 += sum(c > 0 for c in f[:65])
            negative.extend((N, a, d, int(f[d])) for d in support if f[d] < 0)
        print(" strip", strip, "targets", len(group), "nonzero", len(nonzero),
              "forced zero by first-two sum", sum(sum(a[:2]) < N for a in group),
              "positive slots through 64", positive64,
              "negative through 64", sum(d <= 64 for _, _, d, _ in negative),
              "negative total", len(negative), "first negative", negative[:1],
              "first-degree range", (min(starts), max(starts)) if starts else None,
              "nonzero polynomials with support gaps", len(gaps))

    a = ((N+1)//2, (N-1)//2, 3, 2)
    f = F[:, A.index(a)]
    print(" boundary sample", a, "first four nonzero terms",
          [(d, int(c)) for d, c in enumerate(f) if c][:4],
          "[q^64]", f[64], "central coefficient", f[D//2], flush=True)
```
