```python
from itertools import accumulate, combinations
from math import comb
import numpy as np

def partitions(k, cap=None):
    if k == 0:
        yield ()
        return
    for j in range(min(k, k if cap is None else cap), 0, -1):
        for rest in partitions(k - j, j):
            yield (j,) + rest

def targets(n, h):
    for k in range(h + 1):
        for p in partitions(k):
            for q in partitions(k):
                zeros = n - len(p) - len(q)
                if zeros >= 0 and (not q or q[0] <= n - 1):
                    yield k, p + (0,) * zeros + tuple(-v for v in reversed(q))

def interval_table(n, h):
    M = comb(n, 2)
    L = min(M, h * (n - 1))
    # Every entry at degree m counts subsets of m of the M edges.
    assert comb(M, M // 2) <= np.iinfo(np.int64).max
    F = np.zeros((h + 1,) * (n - 1) + (L + 1,), dtype=np.int64)
    F[(0,) * n] = 1
    for i, j in combinations(range(n), 2):
        src = tuple(slice(None, -1) if i <= r < j else slice(None)
                    for r in range(n - 1)) + (slice(None, -1),)
        dst = tuple(slice(1, None) if i <= r < j else slice(None)
                    for r in range(n - 1)) + (slice(1, None),)
        F[dst] += F[src].copy()
    return F

def signed_counts(a, F):
    n = len(a)
    delta = tuple(reversed(range(n)))
    b = tuple(x + y for x, y in zip(a, delta))
    caps = tuple(accumulate(a))
    counts = np.zeros((2, F.shape[-1]), dtype=np.int64)
    # Different permutations query disjoint sets of edge subsets since b
    # is strictly decreasing. The same binomial bound applies to each sum.
    def visit(i, used, D, parity):
        if i == n - 1:
            counts[parity] += F[D]
            return
        prev = D[-1] if D else 0
        for j in range(n):
            d = prev + b[j] - delta[i]
            if d < 0:
                break
            if d > caps[i] or (used >> j) & 1:
                continue
            visit(i + 1, used | (1 << j), D + (d,),
                  parity ^ ((used >> (j + 1)).bit_count() & 1))
    visit(0, 0, (), 0)
    return counts

def direct_expansion(n):
    # Independent small-rank check: multiply the original numerator,
    # then straighten each exponent vector, without interval truncation.
    delta = tuple(reversed(range(n)))
    edges = list(combinations(range(n), 2))
    M = len(edges)
    result = {}
    for mask in range(1 << M):
        b = [2 * x for x in delta]
        for k, (i, j) in enumerate(edges):
            b[j if (mask >> k) & 1 else i] += 1
        if len(set(b)) != n:
            continue
        parity = sum(b[i] < b[j] for i, j in edges) % 2
        a = tuple(x - y - (n - 1) for x, y in zip(sorted(b, reverse=True), delta))
        poly = result.setdefault(a, [0] * (M + 1))
        poly[M - mask.bit_count()] += (-1)**parity
    return result

total = [0] * 4
negative = [0] * 4
for n in range(2, 13):
    h = 3 if n <= 10 else 2
    M = comb(n, 2)
    F = interval_table(n, h)
    direct = direct_expansion(n) if n <= 5 else None
    tested, zero, bad = ([0] * 4 for _ in range(3))
    for k, a in targets(n, h):
        even, odd = signed_counts(a, F)
        c = (even - odd).tolist()
        c += [0] * (M + 1 - len(c))
        if direct is not None:
            assert c == direct.get(a, [0] * (M + 1)), (n, a, c)
        if k == 0:
            assert c == [1] + [0] * M
        if k == 1:
            assert c == [int(1 <= m < n) for m in range(M + 1)]
        tested[k] += 1
        total[k] += 1
        zero[k] += not any(c)
        if min(c) < 0:
            bad[k] += 1
            negative[k] += 1
            if negative[k] <= 3:
                print("NEGATIVE", "n", n, "lambda", tuple(2*i for i in reversed(range(n))),
                      "mu", tuple(n-1+x for x in a), "a", a,
                      "(t_degree, even, odd, difference)",
                      [(M-m, int(even[m]), int(odd[m]), v)
                       for m, v in enumerate(c) if v < 0],
                      "full nonzero (t_degree, coefficient)",
                      [(M-m, v) for m, v in enumerate(c) if v], flush=True)
        if n == 10 and a == (2, 1) + (0,) * 6 + (-1, -2):
            print("Example n=10, a=", a, "(m,even,odd,net), t degree = 45-m:",
                  [(m, int(e), int(o), int(e-o))
                   for m, (e, o) in enumerate(zip(even, odd)) if e or o], flush=True)
    print("n", n, "by exact height 0,1,2,3: tested", tested,
          "identically zero", zero, "with negative term", bad, flush=True)
    del F
print("TOTAL by exact height:", total, "with negative term:", negative)
```
