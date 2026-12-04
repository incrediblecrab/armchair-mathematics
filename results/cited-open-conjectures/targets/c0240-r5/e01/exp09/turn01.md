```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from operator import or_
from functools import reduce

import numpy as np
from scipy.sparse import csr_matrix


def rotate(mask, t, n):
    return ((mask << t) & ((1 << n) - 1)) | (mask >> (n - t))


def direct_size(n, h):
    omissions = set()
    for a in range(n):
        core = rotate((1 << h) - 1, a, n)
        extras = [0] + [1 << x for x in range(n) if not (core >> x) & 1]
        sub = core
        while True:
            omissions.update(sub | e for e in extras)
            if not sub:
                break
            sub = (sub - 1) & core
    return len(omissions)


def trace_sizes(L, ns):
    states = list(combinations(range(L), 2))
    index = {s: p for p, s in enumerate(states)}
    rows, cols = [], []
    for p, (i, j) in enumerate(states):
        for s in ((0, i + 1), (i + 1, j + 1)):
            if s in index:
                rows.append(p)
                cols.append(index[s])
    q = len(states)
    M = csr_matrix((np.ones(len(rows), dtype=np.int64), (rows, cols)),
                   shape=(q, q))
    P = np.eye(q, dtype=np.int64)
    sizes = {}
    for m in range(1, max(ns) + 1):
        P = M @ P
        if m in ns:
            sizes[m] = (1 << m) - int(P.trace())
    return sizes


def check(n, h, D):
    full = (1 << n) - 1
    I = (1 << h) - 1
    shifts = [rotate(D, t, n) for t in range(n)]
    shifts = [s for s in shifts if s & I == I]
    table = {}
    for d in [h] + [e for e in range(n) if e != h]:
        J = rotate(I, d, n)
        blocks = [s for s in shifts if s & J == J]
        row = []
        for x in range(n):
            covered = reduce(or_, (s for s in blocks if (s >> x) & 1), 0)
            if covered != full:
                missing = full ^ covered
                y = (missing & -missing).bit_length() - 1
                return None, (d, x, y)
            row.append(covered)
        table[d] = row
    return [table[d] for d in range(n)], None


def run():
    # If n <= 2h+2, two allowed omissions can cover G, forcing D=G.
    # Otherwise k=|D| >= 2h+2. Also N <= 2^h n(n-h+1) <= 2^h n^2.
    # Thus a strict improvement requires k < 4 log2(n)-2.
    # Four-point coverage requires k^4 >= (n-3)^3. For 2^j <= n < 2^(j+1),
    # j>=7, (2^j-3)^3 > (4(j+1))^4: the LHS grows by at least 8 per
    # step, and the RHS grows by at most (9/8)^4.
    assert (2**7 - 3)**3 > (4 * 8)**4 and 9**4 < 8 * 8**4

    groups = defaultdict(list)
    for n in range(1, 128):
        for h in range(1, n + 1):
            if n <= 2*h + 2:
                continue
            U = (1 << h) * n * (n - h + 1)
            k = min(n - 1, (U - 1).bit_length() - 1)
            if n * comb(k, 4) < comb(n, 4) or k < 2*h + 2:
                continue
            groups[n - h].append((n, h))

    print("After coarse size, four-point and disjoint-omission bounds:",
          sum(map(len, groups.values())), "(n,h) pairs",
          flush=True)
    by_n = Counter()
    failures = Counter()
    parameters = []
    for L, pairs in sorted(groups.items()):
        # For n<=62 even the total number of labelled words fits in int64.
        ns = {n for n, h in pairs if n <= 62}
        sizes = trace_sizes(L, ns) if ns else {}
        for n, h in pairs:
            N = sizes[n] if n in sizes else direct_size(n, h)
            if n <= 18:
                assert N == direct_size(n, h), (n, h, N)
            k = min(n - 1, (N - 1).bit_length() - 1)
            r = 2*h + 2
            if n * comb(k, 4) < comb(n, 4) or k < r:
                continue

            # Validity is increasing in D, so only the largest strictly
            # improving k needs testing. Two allowed omissions can unite
            # to [0,r): take adjacent h-cores followed by two extra points.
            # Hence some translate of D contains [0,r), fixing its rotation.
            parameters.append((n, h, N, k, comb(n-r, k-r)))
            for extra in combinations(range(r, n), k-r):
                D = ((1 << r) - 1) | sum(1 << x for x in extra)
                by_n[n] += 1
                table, failure = check(n, h, D)
                if failure is not None:
                    failures["d=h" if failure[0] == h else "other d"] += 1
                    continue
                print("COUNTEREXAMPLE", {
                    "n": n, "h": h, "D": [x for x in range(n) if D >> x & 1],
                    "B": [x for x in range(n) if not (D >> x & 1)],
                    "N": N, "canonical_size": 1 << k,
                    "coverage_table_as_bitmasks": table,
                })
                return

    print("Surviving (n,h,N,k,number_of_normalized_D):", sorted(parameters))
    print("Normalized targets checked by n:", sorted(by_n.items()))
    print("Total checked:", sum(by_n.values()), "first failure:", dict(failures))
    print("No counterexample in this construction for any n,h>=1.")


run()
```
