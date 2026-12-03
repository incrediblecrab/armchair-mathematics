```python
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cache
from hashlib import sha256
from math import comb
from operator import mul
from struct import pack

P = 998244353
Q = (3, 9)
N = 19
# Inversion raises an exception if any denominator vanishes.
D = [[0] + [pow(1 - pow(q, k, P), -1, P) for k in range(1, N + 1)]
     for q in Q]

sizes, children = [], []
factor = [[], []]
weights = [[], []]

def forests(total, hi):
    """Sorted multisets of rooted-tree IDs with the given total size."""
    if total == 0:
        yield ()
        return
    hi = min(hi, bisect_right(sizes, total) - 1)
    for last in range(hi, -1, -1):
        for prefix in forests(total - sizes[last], last):
            yield prefix + (last,)

@cache
def product(ids, a):
    if not ids:
        return (1,)
    u, v = product(ids[:-1], a), factor[a][ids[-1]]
    out = [0] * (len(u) + len(v) - 1)
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            out[i + j] += x * y
    return tuple(x % P for x in out)

for size in range(1, N // 2 + 1):
    for ids in forests(size - 1, len(sizes) - 1):
        for a, d in enumerate(D):
            h = product(ids, a)  # F(z) = z H(z)
            total = sum(map(mul, h, d[1:])) % P
            b = (total,) + tuple(-x % P for x in h)  # L(F) - F(z)
            factor[a].append(b)
            # Entry i is L(z^(i+1) B(z)); contract the last branch directly.
            weights[a].append(tuple(
                sum(y * d[i + j + 1] for j, y in enumerate(b)) % P
                for i in range(N - size)
            ))
        children.append(ids)
        sizes.append(size)

assert [sizes.count(k) for k in range(1, 10)] == [1, 1, 2, 4, 9, 20, 48, 115, 286]

def trees(n):
    # Unique centroid: all branches have strictly fewer than n/2 vertices.
    yield from forests(n - 1, bisect_right(sizes, (n - 1) // 2) - 1)
    if n % 2 == 0:
        # Two centroids: join an unordered pair of rooted halves at their roots.
        lo, hi = bisect_left(sizes, n // 2), bisect_right(sizes, n // 2)
        for i in range(lo, hi):
            for j in range(i, hi):
                yield children[i] + (j,)

def score(ids, a):
    h = product(ids[:-1], a)
    w = weights[a][ids[-1]]
    assert len(h) <= len(w)
    return sum(map(mul, h, w)) % P

def code(ids):
    return "(" + "".join(code(children[i]) for i in ids) + ")"

def search(n, expected):
    star = (0,) * (n - 1)
    for a, d in enumerate(D):
        direct = sum((-1)**j * comb(n - 1, j) * pow(d[1], n - 1 - j, P)
                     * d[j + 1] for j in range(n)) % P
        assert score(star, a) == direct

    seen, hits = {}, []
    first = Counter()
    count = 0
    for ids in trees(n):
        x, y = score(ids, 0), score(ids, 1)
        first[x] += 1
        key = x * P + y
        if key in seen:
            hits.append((x, y, code(seen[key]), code(ids)))
        else:
            seen[key] = ids
        count += 1

    assert count == expected
    digest = sha256()
    for key in sorted(seen):
        digest.update(pack(">II", *divmod(key, P)))
    print("order", n, "trees", count, "distinct_at_3", len(first),
          "pairs_tied_at_3", sum(k * (k - 1) // 2 for k in first.values()),
          "distinct_at_(3,9)", len(seen), "excess_after_both", len(hits),
          "sha256_sorted_distinct_pairs_be_u32", digest.hexdigest(), flush=True)
    for hit in hits[:20]:
        print("survivor (q=3 residue, q=9 residue, rooted parentheses codes):", hit)

search(18, 123867)
search(19, 317955)
```
