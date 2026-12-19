```python
from itertools import count, islice
from math import comb
from sympy import isprime
import numpy as np

ns = list(islice((n for n in count(8193)
                  if not any(isprime(t) for t in range(n - 2, n + 2))), 32))
print("Selected n:", ns, flush=True)

Q = 65537
assert max(ns) < Q and isprime(Q)
inv = np.array([0] + [pow(x, -1, Q) for x in range(1, Q)], dtype=np.int64)
sqrt = np.full(Q, -1, dtype=np.int64)
v = np.arange((Q + 1) // 2, dtype=np.int64)
sqrt[v * v % Q] = v

periods = (3, 5, 7)
prefix = {p: [0] * 5 for p in periods}
covered = [0] * 4
mod_hits = [0] * 4
exact_hits = [0] * 4

for n in ns:
    row = [1]
    for k in range(n):
        row.append(-row[-1] * (n - k) // (k + 1))
    assert row[-1] == (-1)**n
    cols = [row]
    for j in range(1, 4):
        cols.append([k * x for k, x in enumerate(cols[-1])])
    assert all(sum(col) == 0 for col in cols)

    K = np.arange(n + 1, dtype=np.int64)
    G = np.arange(-1, n + 1, dtype=np.int64)  # -1 means no guessed flip
    base = np.array([[x % Q for x in col] for col in cols], dtype=np.int64)
    assert np.all(base[0] != 0)

    for p in periods:
        buckets = [[sum(col[r::p]) for r in range(p)] for col in cols]
        for h in range(4):
            covered[h] += (2**p - 2) * comb(n + 1, h)

        for mask in range(1, 2**p - 1):
            residues = [r for r in range(p) if (mask >> r) & 1]
            M = [sum(b[r] for r in residues) for b in buckets]
            prefix[p][next((j for j, x in enumerate(M) if x), 4)] += 1
            T = np.array([(-x) % Q for x in M], dtype=np.int64)
            signs = np.array([1 - 2 * ((mask >> r) & 1) for r in range(p)])
            W = (base * signs[K % p]) % Q

            def verify(A):
                mod_hits[len(A)] += 1
                F = [(mask >> (k % p)) & 1 for k in range(n + 1)]
                for k in A:
                    F[k] ^= 1
                assert len(set(A)) == len(A) and 0 < sum(F) < n + 1
                moments = tuple(sum(x for x, bit in zip(col, F) if bit) for col in cols)
                assert all(x % Q == 0 for x in moments)
                if moments == (0, 0, 0, 0):
                    exact_hits[len(A)] += 1
                    print("EXACT HIT: n, p, mask, flips, moments:",
                          n, p, mask, A, moments, flush=True)

            if not T.any():
                verify(())
            if T[0]:
                a = int(T[1] * inv[T[0]] % Q)
                if a <= n and np.array_equal(W[:, a], T):
                    verify((a,))

            # Solve for two remaining distinct flips. For three flips, guess
            # only the smallest location to count each set exactly once.
            R = np.empty((4, n + 2), dtype=np.int64)
            R[:, 0] = T
            R[:, 1:] = (T[:, None] - W) % Q
            r0, r1, r2, r3 = R
            det = (r0 * r2 - r1 * r1) % Q
            s = (r0 * r3 - r1 * r2) * inv[det] % Q
            t = (r1 * r3 - r2 * r2) * inv[det] % Q
            d = sqrt[(s * s - 4 * t) % Q]
            a = (s + d) * inv[2] % Q
            b = (s - d) * inv[2] % Q
            i = np.flatnonzero((det != 0) & (d > 0) & (a <= n) & (b <= n)
                               & (G < a) & (G < b))
            good = np.all((W[:, a[i]] + W[:, b[i]] - R[:, i]) % Q == 0, axis=0)
            for u in i[good]:
                pair = tuple(sorted((int(a[u]), int(b[u]))))
                verify(pair if G[u] == -1 else (int(G[u]),) + pair)

print("Baseline counts by period and number of leading zero integer moments (0..4):", prefix)
print("Mask/flip sets covered, by flip count 0..3:", covered)
print("Complete modular matches, by flip count:", mod_hits)
print("Verified integer matches, by flip count:", exact_hits)
```
