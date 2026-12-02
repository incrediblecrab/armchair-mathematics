```python
from itertools import combinations, product
from math import comb
import numpy as np

def factor_counts(n):
    edges = list(combinations(range(n), 2))
    M = len(edges)
    # Low 5 bits store k; each subsequent 3-bit field stores one r_i.
    codes = np.array([0], dtype=np.int32)
    for i, j in edges:
        codes = np.concatenate((codes + (1 << (5 + 3*i)),
                                codes + (1 << (5 + 3*j)) + 1))
    keys, multiplicities = np.unique(codes, return_counts=True)
    scores, row = np.unique(keys >> 5, return_inverse=True)
    counts = np.zeros((len(scores), M + 1), dtype=np.int32)
    counts[row, keys & 31] = multiplicities
    assert counts.sum(axis=0).tolist() == [comb(M, k) for k in range(M + 1)]
    r = ((scores[:, None] >> (3*np.arange(n))) & 7).astype(np.int16)
    return edges, r, counts

def search(n):
    edges, r, counts = factor_counts(n)
    M = len(edges)
    delta = np.arange(n-1, -1, -1)
    places = 1 << (6*np.arange(n, dtype=np.int64))
    patterns = positive = cancelled = negative = with_odd = 0
    hit = zero_example = None
    largest_zero = 0

    for gaps in product(range(2, n+1) if n <= 6 else (2, 3), repeat=n-1):
        lam = np.cumsum((0,) + gaps[::-1], dtype=np.int16)[::-1]
        a = r + lam
        live = np.ones(len(r), dtype=bool)
        odd = np.zeros(len(r), dtype=bool)
        for i, j in edges:
            if lam[i] - lam[j] < n:
                live &= a[:, i] != a[:, j]
                odd ^= a[:, i] < a[:, j]

        ids = np.flatnonzero(live)
        # Ascending sort, with the largest entry in the most significant field.
        labels = np.sort(a[ids], axis=1) @ places
        order = np.argsort(labels)
        labels, ids = labels[order], ids[order]
        starts = np.r_[0, 1 + np.flatnonzero(labels[1:] != labels[:-1])]
        group_labels = labels[starts]
        p, o = counts[ids], odd[ids, None]
        E = np.add.reduceat(p * ~o, starts, axis=0, dtype=np.int32)
        O = np.add.reduceat(p * o, starts, axis=0, dtype=np.int32)
        C = E - O

        def witness(g, k):
            label = int(group_labels[g])
            beta = [(label >> (6*i)) & 63 for i in reversed(range(n))]
            return dict(n=n, gaps=gaps, lam=lam.tolist(),
                        mu=(beta-delta).tolist(), k=int(k),
                        even=int(E[g,k]), odd=int(O[g,k]), coefficient=int(C[g,k]))

        if n >= 2 and all(d == 2 for d in gaps):
            mu = np.full(n, n-1)
            mu[0] += 1
            mu[-1] -= 1
            label = (mu + delta)[::-1] @ places
            g = np.searchsorted(group_labels, label)
            assert group_labels[g] == label
            assert C[g].tolist() == [int(M-n+1 <= k < M) for k in range(M+1)]

        patterns += 1
        with_odd += int(o.any())
        positive += int(np.count_nonzero(C > 0))
        negative += int(np.count_nonzero(C < 0))
        zero_mass = np.where(C == 0, O, 0)
        cancelled += int(np.count_nonzero(zero_mass))
        if zero_mass.max() > largest_zero:
            g, k = np.unravel_index(zero_mass.argmax(), C.shape)
            largest_zero = int(zero_mass[g,k])
            zero_example = witness(g, k)
        if hit is None and C.min() < 0:
            g, k = np.unravel_index(C.argmin(), C.shape)
            hit = witness(g, k)
            hit["even_by_degree"] = E[g].tolist()
            hit["odd_by_degree"] = O[g].tolist()
            print("COUNTEREXAMPLE", hit, flush=True)

    print(dict(n=n, patterns=patterns, choices_per_pattern=2**M,
               distinct_scores=len(r), patterns_with_odd_terms=with_odd,
               positive_coefficients=positive, cancelled_to_zero=cancelled,
               negative_coefficients=negative), flush=True)
    if zero_example:
        print("Largest exact cancellation:", zero_example, flush=True)

for n in range(1, 8):
    search(n)
```
