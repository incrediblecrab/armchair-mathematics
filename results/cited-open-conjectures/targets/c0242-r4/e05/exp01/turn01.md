```python
from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import product
from time import monotonic
import numpy as np

def halfrow(m):
    b = [1]
    for j in range(m // 2):
        b.append(b[-1] * (m - j) // (j + 1))
    return b[:-1], b[-1] // 2

# Normalize the center sign to -1. A signed index +/- (j+1) records T_j.
def unrestricted(b, target):
    cut = min(7, len(b))
    low = defaultdict(list)
    for t in product((-1, 0, 1), repeat=cut):
        low[sum(x * a for x, a in zip(t, b))].append(
            tuple((j + 1) * x for j, x in enumerate(t) if x))
    mass = [0]
    for a in b:
        mass.append(mass[-1] + a)
    def visit(h, r, upper):
        if abs(r) > mass[h]:
            return
        if h == cut:
            for lower in low.get(r, ()):
                yield lower + upper
            return
        a = b[h - 1]
        yield from visit(h - 1, r, upper)
        yield from visit(h - 1, r - a, (h,) + upper)
        yield from visit(h - 1, r + a, (-h,) + upper)
    return list(visit(len(b), target, ()))

def rounded_pair_match(b, target):
    # A true sum survives truncation to the top 55 bits within 4 units.
    # Allowing repeated indices here can only introduce false positives.
    shift = max(0, (2 * target).bit_length() - 55)
    w = np.array([a >> shift for a in b if a >> shift], dtype=np.int64)
    z = np.concatenate(([np.int64(0)], w, -w))
    p = (z[:, None] + z[None, :]).ravel()
    p.sort()
    need = (target >> shift) - p[::-1]
    j = np.searchsorted(p, need - 4)
    valid = j < len(p)
    return bool(np.any(p[j[valid]] <= need[valid] + 4))

def sparse_exact(b, target):
    # For each upper pair, match its exact residual against lower pairs.
    where = {a: k for k, a in enumerate(b)}
    out = set()
    def save(terms):
        out.add(tuple(sorted(terms, key=abs)))
    for i in range(bisect_left(b, (target + 3) // 4), len(b)):
        for s in (-1, 1):
            top = (s * (i + 1),)
            r = target - s * b[i]
            if not r:
                save(top)
            for j in range(bisect_left(b, (abs(r) + 2) // 3, 0, i), i):
                for t in (-1, 1):
                    pair = top + (t * (j + 1),)
                    v = r - t * b[j]
                    if not v:
                        save(pair)
                        continue  # Two distinct remaining weights cannot cancel.
                    k = where.get(abs(v), j)
                    if k < j:
                        save(pair + ((k + 1) if v > 0 else -(k + 1),))
                    for k in range(bisect_left(b, (abs(v) + 1) // 2, 0, j), j):
                        for u in (-1, 1):
                            last = v - u * b[k]
                            l = where.get(abs(last), k)
                            if l < k:
                                save(pair + (u * (k + 1),
                                             (l + 1) if last > 0 else -(l + 1)))
    return sorted(out)

def join(m, a, b, flip):
    h = m // 2
    edges = [{abs(v) - 1: (1 if v > 0 else -1) * f for v in sig}
             for sig, f in ((a, 1), (b, flip))]
    word = [0] * (m + 2)
    word[h], word[h + 1] = -1, -flip
    todo = [h, h + 1]
    while todo:
        k = todo.pop()
        for i in (0, 1):
            j = k - i
            if not 0 <= j <= m or j == h:
                continue
            t = edges[i].get(min(j, m - j), 0)
            if t and t != word[k]:
                return None
            y, value = i + m - j, t or -word[k]
            if word[y] and word[y] != value:
                return None
            if not word[y]:
                word[y] = value
                todo.append(y)
    assert all(word)
    return tuple(word)

def test_extensions(m, sigs, totals):
    h = m // 2
    b, target = halfrow(m)
    row = b + [2 * target] + b[::-1]
    assert len(set(sigs)) == len(sigs)
    for sig in sigs:
        assert sum((1 if x > 0 else -1) * b[abs(x) - 1] for x in sig) == target
    weights = {}
    for d in (2, 3):
        n = m + d
        c = 1
        weights[d] = []
        for k in range(n + 1):
            weights[d].append(tuple((1 - 2 * (k % 2)) * c * (2*k-n)**j
                                    for j in range(4)))
            c = c * (n - k) // (k + 1)
    prefixes = set()
    for a, b_sig, flip in product(sigs, sigs, (-1, 1)):
        totals["ordered signed pairs"] += 1
        w = join(m, a, b_sig, flip)
        if w is None:
            continue
        assert w not in prefixes
        prefixes.add(w)
        assert all(sum(x*y for x, y in zip(row, w[i:])) == 0 for i in (0, 1))
        totals["compatible prefixes"] += 1
        for d in (2, 3):
            n = m + d
            for ext in product((-1, 1), repeat=d-1):
                support = [k for k, x in enumerate(w + ext) if x == 1-2*(k % 2)]
                if len(support) in (0, n + 1):
                    totals[f"m+{d} constant"] += 1
                    continue
                M = tuple(sum(weights[d][k][j] for k in support) for j in range(4))
                deficit = next((j for j, v in enumerate(M) if v), 4)
                totals[f"m+{d} deficit {deficit}"] += 1
                if deficit == 4:
                    print("HIT", n, "support", support, "M", M, flush=True)
    return prefixes

start = monotonic()
small = Counter()
for m in range(2, 61, 2):
    b, target = halfrow(m)
    sigs = unrestricted(b, target)
    sparse = {s for s in sigs if len(s) <= 4}
    assert sparse == set(sparse_exact(b, target))
    assert not sparse or rounded_pair_match(b, target)
    small["normalized signatures"] += len(sigs)
    small["normalized sparse signatures"] += len(sparse)
    prefixes = test_extensions(m, sigs, small)
    if m <= 10:
        row = b + [2*target] + b[::-1]
        brute = {w for w in product((-1, 1), repeat=m+2)
                 if w[m//2] == -1 and
                 all(sum(x*y for x, y in zip(row, w[i:])) == 0 for i in (0, 1))}
        assert prefixes == brute
    if len(sigs) > 1 or sparse:
        print("small m, signatures, sparse, compatible:",
              m, len(sigs), len(sparse), len(prefixes))
print("ALL even m=2..60:", dict(sorted(small.items())), flush=True)

large = Counter()
positive_rows = []
for m in range(8190, 8703, 2):
    b, target = halfrow(m)
    large["rows"] += 1
    if not rounded_pair_match(b, target):
        continue
    large["passed rounded two-plus-two"] += 1
    sigs = sparse_exact(b, target)
    if sigs:
        positive_rows.append((m, sigs))
        large["normalized sparse signatures"] += len(sigs)
        test_extensions(m, sigs, large)
print("SPARSE even m=8190..8702:", dict(sorted(large.items())))
print("exact positive rows and signed signatures:", positive_rows)
print("seconds:", round(monotonic() - start, 2))
```
