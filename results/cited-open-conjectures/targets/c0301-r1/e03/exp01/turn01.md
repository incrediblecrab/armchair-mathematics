```python
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
import numpy as np

def product_counts(B, N):
    n = len(B) - 1
    M = 2 * (sum(B) + n)
    L = [sum(B[i:]) for i in range(1, n + 1)]
    numerator = [0] * M
    numerator[0] = n
    for i in range(n):
        for j in range(i + 1, n):
            for e in (L[i] - L[j] + j - i, L[i] + L[j] + 2*n - i - j - 1):
                assert 0 < e < M
                numerator[e] += 1
                numerator[M - e] += 1
    p = [1] + [0] * N
    for s in range(1, N + 1):
        power = numerator[s % M] - (n - 1) - int(s % 2 == 0)
        for _ in range(max(power, 0)):
            for w in range(N, s - 1, -1):
                p[w] -= p[w - s]
        for _ in range(max(-power, 0)):
            for w in range(s, N + 1):
                p[w] += p[w - s]
    return p

def experiment(labels, N):
    n, k = len(labels) - 1, sum(labels)
    m, M = 2*n - 1, 2*(k + n)
    all_B = set(permutations(labels))
    reps = sorted(B for B in all_B if B <= B[::-1])

    # For any fixed incoming state, completions inject into unrestricted
    # coloured partitions. Certify the integer width before doing any transfers.
    bound = [1] + [0] * N
    for s in range(1, N + 1):
        for _ in range(n if s % 2 == 0 else n - 1):
            for w in range(s, N + 1):
                bound[w] += bound[w - s]
    assert max(bound) < 2**64

    @lru_cache(None)
    def states(d):
        return list(combinations_with_replacement(range(k + 1), d))

    @lru_cache(None)
    def edges(d, r):
        # d stored heights from t-1; r actual cells on diagonal t.
        old = np.asarray(states(d), dtype=np.int32)
        keep = min(r, m - 1)
        lookup = np.full((k + 1)**keep, -1, dtype=np.int32)
        for idx, h in enumerate(states(keep)):
            code = 0
            for x in h:
                code = (k + 1)*code + x
            lookup[code] = idx

        result = []
        # The cells at fixed t form a path segment, so sum(v) <= k.
        for cumulative in states(r):
            v = tuple(b - a for a, b in zip((0,) + cumulative, cumulative))
            h = np.zeros(len(old), dtype=np.int32)
            code = np.zeros_like(h)
            for j, f in enumerate(v):
                if 1 <= j <= d:
                    h = np.maximum(h, old[:, j - 1])
                h = h + f
                if j < keep:
                    code = (k + 1)*code + h
            src = np.flatnonzero(h <= k)
            dst = lookup[code[src]]
            assert np.all(dst >= 0)
            result.append((v, src, dst))
        return result

    def step(t, boundary, tail):
        d, r = min(2*t, m - 1), min(2*t + 2, m)
        sizes = tuple(2*t - j for j in range(r))
        assert len(boundary) == sum(i <= 0 for i in sizes)
        out = np.zeros((len(states(d)), N + 1), dtype=np.uint64)
        for v, src, dst in edges(d, r):
            if boundary and v[-len(boundary):] != boundary:
                continue
            w = sum(i*f for i, f in zip(sizes, v) if i > 0)
            if w <= N:
                out[src, w:] += tail[dst, :N + 1 - w]
        return out

    tail = np.zeros((len(states(m - 1)), N + 1), dtype=np.uint64)
    tail[:, 0] = 1
    for t in range((N + m - 1)//2, n - 1, -1):
        tail = step(t, (), tail)

    patterns = {
        B: tuple((B[n],) if t == n - 1 else
                 (B[0] if t == 0 else 0, B[t + 1]) for t in range(n))
        for B in reps
    }
    tails = {(): tail}
    for t in range(n - 1, -1, -1):
        keys = {p[t:] for p in patterns.values()}
        tails = {key: step(t, key[0], tails[key[1:]]) for key in keys}

    first = None
    samples = []
    endpoints = []
    for B in reps:
        lhs = tails[patterns[B]][0].tolist()
        rhs = product_counts(B, N)
        assert rhs == product_counts(B[::-1], N)
        mismatch = next((w for w in range(N + 1) if lhs[w] != rhs[w]), None)
        if mismatch is not None:
            record = (mismatch, B, lhs[mismatch], rhs[mismatch])
            first = record if first is None else min(first, record)
        if B in (tuple(labels), (0, 1, 0, 2, 3), (1, 0, 3, 0, 2)):
            samples.append((B, lhs[M::M], rhs[M::M]))
        endpoints.append((lhs[N], B))
    print("rank, modulus, last weight:", n, M, N)
    print("ordered boundaries, reversal classes, coefficient comparisons:",
          len(all_B), len(reps), len(reps)*(N + 1))
    print("first mismatch (weight, boundary, array, product):", first)
    print("checkpoints at M,2M,3M,4M (boundary, array, product):", samples)
    print("min/max at last weight (array count, boundary):",
          min(endpoints), max(endpoints), flush=True)

experiment((0, 1, 2, 3), 72)
experiment((0, 0, 1, 2, 3), 80)
```
