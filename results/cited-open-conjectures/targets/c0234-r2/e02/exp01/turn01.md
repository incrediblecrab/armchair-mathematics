```python
import numpy as np

# Encoding: 0, 1, w, w+1 with w^2=w+1. Addition is XOR.
M = np.array([[0, 0, 0, 0], [0, 1, 2, 3],
              [0, 2, 3, 1], [0, 3, 1, 2]], dtype=np.uint8)

def branch(n, k, first):
    # Columns are paths, initially [0] -> <first,0,...,0>.
    cur = np.zeros((k + 1, 1), dtype=np.uint8)
    cur[0, 0] = first
    prev = np.zeros(1, dtype=np.uint8)
    for depth in range(2, n + 1):
        m = cur.shape[1]
        old = np.repeat(cur, 3, axis=1)
        new = np.empty_like(old)
        new[0] = np.repeat(prev, 3) ^ np.tile(np.array([1, 2, 3], np.uint8), m)
        new[1] = 0
        L, R = (new, old) if depth % 2 == 0 else (old, new)
        for i in range(2, k + 1):
            rhs = M[R[0], L[i-2]] if i % 4 >= 2 else M[L[0], R[i-2]]
            new[i] = old[i] ^ rhs
            if i == 2 and depth % 2 == 0:
                new[1] = new[2]
        prev, cur = old[0].copy(), new

    # Most significant digit is coordinate 0; dropping coordinate k is >> 2.
    key = np.zeros(cur.shape[1], dtype=np.uint64)
    for row in cur:
        key <<= 2
        key |= row
    assert len(key) == 3**(n-1)
    return key, prev

def colors(index, first, n):
    digits = []
    for _ in range(n - 1):
        index, digit = divmod(index, 3)
        digits.append(1 + digit)
    assert index == 0
    seq = [0, first]  # Includes the starting left color.
    for delta in reversed(digits):
        seq.append(seq[-2] ^ delta)
    return seq

def replay(seq, k):
    path = [(0,) * (k + 1)]
    for depth, color in enumerate(seq[1:], 1):
        old = path[-1]
        new = [color] + [0] * k
        L, R = (old, new) if depth % 2 else (new, old)
        for i in range(2, k + 1):
            a, b = (R[0], L[i-2]) if i % 4 >= 2 else (L[0], R[i-2])
            new[i] = old[i] ^ int(M[a, b])
            if i == 2 and depth % 2 == 0:
                new[1] = new[2]
        assert L[1] == L[2] and R[1] == 0
        path.append(tuple(new))
    return path

for n in (11, 13):
    k = 2*n - 4
    a, pa = branch(n, k, 0)
    indices = {}
    counts = {k: [], k-1: []}
    witnesses = {}
    for dim in counts:
        keys = ((a >> (2*(k-dim))) << 2) | pa
        order = np.argsort(keys)
        indices[dim] = keys[order], order

    for first in (1, 2, 3):
        b, pb = branch(n, k, first)
        for dim in counts:
            sorted_keys, order = indices[dim]
            base = (b >> (2*(k-dim))) << 2
            # Low two bits are the penultimate color. Count all equal
            # endpoints, subtracting exactly the equal-penultimate pairs.
            lo = sorted_keys.searchsorted(base)
            hi = sorted_keys.searchsorted(base + 4)
            same_lo = sorted_keys.searchsorted(base | pb)
            same_hi = sorted_keys.searchsorted(base | pb, side="right")
            matches = (hi - lo) - (same_hi - same_lo)
            counts[dim].append(int(matches.sum(dtype=np.int64)))
            if dim not in witnesses and np.any(matches):
                j = int(np.flatnonzero(matches)[0])
                rank = lo[j] if lo[j] < same_lo[j] else same_hi[j]
                assert rank < hi[j]
                i = int(order[rank])
                s, t = colors(i, 0, n), colors(j, first, n)
                P, Q = replay(s, dim), replay(t, dim)
                assert P[-1] == Q[-1] and s[1] != t[1] and s[-2] != t[-2]
                circuit = P + Q[-2:0:-1]
                assert len(circuit) == 2*n
                assert all(circuit[h-1] != circuit[(h+1) % (2*n)]
                           for h in range(2*n))
                distinct = len({(h % 2, v) for h, v in enumerate(circuit)})
                witnesses[dim] = (s, t, P[-1], distinct)

    print("n =", n, "paths per first neighbor =", len(a), flush=True)
    for dim in counts:
        print("k =", dim, "joins by first color 1,2,3 =", counts[dim],
              "total =", sum(counts[dim]))
        if dim in witnesses:
            s, t, endpoint, distinct = witnesses[dim]
            print("  absolute color words, including starting left zero:",
                  ''.join(map(str, s)), ''.join(map(str, t)))
            print("  shared right endpoint =", ''.join(map(str, endpoint)),
                  "distinct circuit vertices =", distinct)
        else:
            print("  No join; Theorem 1 maps every edge to the zero edge "
                  "by the inverse of its stated automorphism.")
```
