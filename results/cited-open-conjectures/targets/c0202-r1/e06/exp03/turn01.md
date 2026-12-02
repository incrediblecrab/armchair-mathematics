```python
import numpy as np
from collections import Counter

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for s in (1, 2, 4, 8, 16, 32):
        x = x ^ (x >> s)
    return x

def minimum_rank(words, n):
    z = words.copy()
    best = rank(z)
    for _ in range(1, n):
        z = ((z << 1) & ((1 << n) - 1)) | (z >> (n - 1))
        best = np.minimum(best, rank(z))
    return best

def mechanical(n, k):
    w = 0
    for i in range(n):
        w = (w << 1) | (((i + 1) * k) // n - (i * k) // n)
    return w

for n in (47, 53, 61):
    inf = 1 << n
    mask = inf - 1
    bits = np.array([1 << (n - 1 - i) for i in range(n)], dtype=np.uint64)
    raw, params = [], []
    for k in range(1, n):
        w = mechanical(n, k)
        for i in range(-1, n):
            y = w if i == -1 else w ^ int(bits[i])
            if y not in (0, mask):
                raw.append(y)
                params.append((k, i))  # -1 = base; otherwise zero-based from left
    origins = {}
    for a, p in zip(minimum_rank(np.array(raw, dtype=np.uint64), n), params):
        origins.setdefault(int(a), p)
    sources = sorted(origins)
    stats, gap_bins = Counter(), Counter()
    hits, max_gap, switched_example = [], None, None
    for start in range(0, len(sources), 128):
        A = np.array(sources[start:start+128], dtype=np.uint64)[:, None]
        X = gray(A)
        Y = X ^ bits
        R = rank(Y)
        M = minimum_rank(Y, n)
        assert np.all(M <= R)
        forward = M > A
        aligned = M == R
        G_all = np.where(forward, M, inf).min(axis=1)
        H_all = np.where(forward & aligned, M, inf).min(axis=1)
        stats["G<H_including_constants"] += int(np.count_nonzero(G_all < H_all))
        forward &= (Y != mask) & (Y != 0)
        G = np.where(forward, M, inf).min(axis=1)
        H = np.where(forward & aligned, M, inf).min(axis=1)
        assert np.all(G <= H)
        switches = forward & ~aligned
        stats["upward_flip_positions"] += int(forward.sum())
        stats["upward_switched_positions"] += int(switches.sum())
        stats["sources_with_upward_switch"] += int(switches.any(axis=1).sum())
        if switched_example is None and switches.any():
            u, i = map(int, np.argwhere(switches)[0])
            switched_example = (int(A[u, 0]), origins[int(A[u, 0])], i,
                                int(R[u, i]), int(M[u, i]), int(G[u]), int(H[u]))
        for a, g, h in zip(A[:, 0].tolist(), G.tolist(), H.tolist()):
            if g == inf:
                stats["both_infinite"] += 1
                assert gray(a) == (1 << (n - 1)) - 1  # terminal nonconstant
                continue
            if g < h:
                stats["G<H_nonconstant"] += 1
                if len(hits) < 10:
                    hits.append((origins[a], a, g, h if h < inf else "inf"))
            else:
                stats["finite_G=H"] += 1
            gap = g - a
            bucket = next((b for b in (1, 16, 256, 4096, 65536) if gap <= b), ">65536")
            gap_bins[bucket] += 1
            if max_gap is None or gap > max_gap[0]:
                max_gap = (gap, a, g, origins[a])
    print("n", n, "nonconstant_inputs", len(raw), "distinct_sources", len(sources),
          "stats", dict(stats), "hits", hits, flush=True)
    print("G-a bins (upper inclusive)", dict(gap_bins), "max (gap,a,G,origin)", max_gap,
          "switch example (a,origin,flip,raw_rank,min_rank,G,H)", switched_example, flush=True)
```
