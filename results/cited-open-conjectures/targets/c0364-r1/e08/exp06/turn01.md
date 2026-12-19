```python
from collections import Counter
from functools import cache
from itertools import accumulate
from time import monotonic

started = monotonic()
R = 9

def descent_groups(N):
    counts = {}
    shape = [1]

    def grow(k, prev, mask, desc):
        if desc > R - 1 or desc + N - k < R - 1:
            return
        if k == N:
            key = (tuple(shape), mask)
            counts[key] = min(4, counts.get(key, 0) + 1)
            return
        h = len(shape)
        for j in range(min(R, h + 1)):
            if 0 < j < h and shape[j] == shape[j-1]:
                continue
            if j == h:
                shape.append(0)
            shape[j] += 1
            down = j > prev
            grow(k + 1, j, mask | (int(down) << (k-1)), desc + down)
            shape[j] -= 1
            if j == h:
                shape.pop()

    grow(1, 0, 0, 0)
    return counts

def composition(mask, N):
    cuts = [0] + [j for j in range(1, N) if mask & (1 << (j-1))] + [N]
    return tuple(y-x for x, y in zip(cuts, cuts[1:]))

def boundary(a):
    lam = [0] * R
    for i in reversed(range(R-1)):
        lam[i] = lam[i+1] + a[i+1] - 1
    return tuple(lam), tuple(x+y for x, y in zip(lam, a))

def lr(a, mu, M, witnesses=False):
    lam, nu = boundary(a)
    target = tuple(M*x for x in mu)
    h = len(mu)
    left = [M*x+1 for x in lam]
    right = [M*x for x in nu]
    bounds = []
    for i in range(R):
        row = []
        for c in range(right[i], left[i]-1, -1):
            lo = 1 + sum(left[p] <= c <= right[p] for p in range(i))
            hi = h - sum(left[p] <= c <= right[p] for p in range(i+1, R))
            row.append((lo, min(i+1, hi)))
        bounds.append(row)

    words = []
    path = []

    def next_row(i, prefix, upper):
        if i == R:
            assert prefix == target
            if witnesses:
                words.append("/".join(path))
            return 1
        # Each remaining reverse-read row is a horizontal strip of
        # outer-corner additions to the partition of prefix letter counts.
        remaining = R-i
        if any(prefix[j] < target[j+remaining] for j in range(h-remaining)):
            return 0
        used = list(prefix)
        row = []
        L = len(bounds[i])

        def fill(t, ceiling):
            if t == L:
                if witnesses:
                    path.append("".join(map(str, row)))
                value = visit(i+1, tuple(used), tuple(row[-M:]))
                if witnesses:
                    path.pop()
                return value
            lo, hi = bounds[i][t]
            if i and t < M:
                lo = max(lo, upper[t]+1)
            value = 0
            for v in range(lo, min(ceiling, hi)+1):
                j = v-1
                if used[j] == target[j] or (j and used[j] == used[j-1]):
                    continue
                used[j] += 1
                row.append(v)
                value += fill(t+1, v)
                row.pop()
                used[j] -= 1
            return value

        return fill(0, h)

    visit = next_row if witnesses else cache(next_row)
    count = visit(0, (0,)*h, ())
    if not witnesses:
        visit.cache_clear()
    return (count, tuple(words)) if witnesses else count

seen = set()
all_hist = Counter()
for N in range(9, 16):
    if monotonic()-started > 240:
        break
    groups = descent_groups(N)
    triples = sorted((mask, mu) for (mu, mask), multiplicity in groups.items()
                     if multiplicity == 3)
    print("area", N, "nonempty_groups", len(groups),
          "coefficient_three", len(triples), flush=True)
    hist = Counter()
    for mask, mu in triples:
        a = composition(mask, N)
        f2 = lr(a, mu, 2)
        hist[f2] += 1
        if f2 not in seen or f2 not in (5, 6):
            lam, nu = boundary(a)
            f1, words = lr(a, mu, 1, True)
            assert f1 == 3 and len(set(words)) == 3
            print("certificate: a,lambda,mu,nu =", a, lam, mu, nu,
                  "base reverse-row words =", words, "F(2) =", f2, flush=True)
            seen.add(f2)
        if f2 not in (5, 6):
            if f2 <= 50:
                print("doubled reverse-row words =", lr(a, mu, 2, True)[1])
            raise SystemExit
        if monotonic()-started > 265:
            break
    all_hist.update(hist)
    print("doubled histogram", sorted(hist.items()), "completed",
          sum(hist.values()), "/", len(triples), "seconds",
          round(monotonic()-started, 1), flush=True)
    if sum(hist.values()) != len(triples):
        break
print("total doubled histogram", sorted(all_hist.items()))
```
