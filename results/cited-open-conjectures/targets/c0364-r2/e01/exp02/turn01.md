```python
from collections import Counter
from functools import cache
from itertools import accumulate

def contents(total, n, cap):
    if n == 0:
        if total == 0:
            yield ()
        return
    for x in range(min(cap, total - n + 1), (total + n - 1) // n - 1, -1):
        for tail in contents(total - x, n - 1, x):
            yield (x,) + tail

@cache
def predecessors(s, k):
    # Remove d_i cells from row i, with 0 <= d_i <= s_i - s_{i+1}.
    padded = s + (0,)
    def visit(i, left, prefix):
        if i == len(s):
            if left == 0:
                yield tuple(x for x in prefix if x)
            return
        lo = max(0, left - padded[i + 1])
        hi = min(left, padded[i] - padded[i + 1])
        for d in range(lo, hi + 1):
            yield from visit(i + 1, left - d, prefix + (s[i] - d,))
    return tuple(visit(0, k, ()))

@cache
def K(s, a):
    if not a:
        return int(not s)
    if len(s) > len(a):
        return 0
    # Letters <= j must lie in the first j rows.
    if any(x < y for x, y in zip(accumulate(s), accumulate(a))):
        return 0
    return sum(K(t, a[:-1]) for t in predecessors(s, a[-1]))

def chains(s, a, width):
    if not a:
        yield ()
        return
    row = s + (0,) * (width - len(s))
    for t in predecessors(s, a[-1]):
        if K(t, a[:-1]):
            for prefix in chains(t, a[:-1], width):
                yield prefix + row

def scale(x, m):
    return tuple(m * v for v in x)

def dimension_bound(s, a):
    # At a saturated prefix j, level j is exactly s[:j], and those
    # first j rows are frozen thereafter. Work on the resulting blocks.
    s = s + (0,) * (len(a) - len(s))
    start = bound = 0
    for end, (x, y) in enumerate(zip(accumulate(s), accumulate(a)), 1):
        if x != y:
            continue
        top = s[start:end]
        b = len(top)
        for j in range(1, b):
            # top[i] >= level_j[i] >= top[i+b-j]; layer sum is fixed.
            free = sum(top[i] != top[i + b - j] for i in range(j))
            bound += max(0, free - 1)
        start = end
    return bound

shapes = sorted({(p,) * u + (q,) * v
                 for p in range(2, 7) for q in range(1, p)
                 for u in (1, 2) for v in (2, 3) if p*u + q*v <= 18},
                key=lambda s: (sum(s), s))
scanned = Counter()
profiles = Counter()
bounds = Counter()
sum_mismatches = Counter()
examples = {}
exceptions = []
for s in shapes:
    for n in range(4, 8):
        for a in contents(sum(s), n, sum(s)):
            scanned[n] += 1
            if K(s, a) != 3:
                continue
            base = list(chains(s, a, len(s)))
            assert len(set(base)) == len(base) == 3
            counts = (3,) + tuple(K(scale(s, m), scale(a, m)) for m in (2, 3, 4))
            profiles[n, counts] += 1
            bounds[counts, dimension_bound(s, a)] += 1
            for m, actual in zip((2, 3, 4), counts[1:]):
                sums = {tuple(i*x + j*y + (m-i-j)*z for x, y, z in zip(*base))
                        for i in range(m + 1) for j in range(m - i + 1)}
                if len(sums) != actual:
                    sum_mismatches[m, len(sums), actual] += 1
            if counts not in ((3, 5, 7, 9), (3, 6, 10, 15)):
                exceptions.append((s, a, counts, base))
            active = sum(K(t, a[:-1]) > 0 for t in predecessors(s, a[-1]))
            key = counts
            score = (active < 2, sum(s), len(a), s, a)
            if key not in examples or score < examples[key][0]:
                examples[key] = (score, s, a)

print("shapes:", len(shapes), "scanned by content length:", sorted(scanned.items()))
print("profiles (length, counts):", sorted(profiles.items()))
print("profiles (counts, dimension upper bound):", sorted(bounds.items()))
print("M-fold sum mismatches:", sorted(sum_mismatches.items()))
print("exceptions:", len(exceptions), exceptions[:3])
for counts, (_, s, a) in sorted(examples.items()):
    D = tuple(sum(a[i+1:]) for i in range(len(a)))
    E = tuple(x+y for x, y in zip(D, a))
    print("example: (D,kappa,E) =", (D, s, E), "a =", a, "counts =", counts)
    for m in (1, 2, 3, 4):
        sm, am = scale(s, m), scale(a, m)
        terms = [(t, K(t, am[:-1])) for t in predecessors(sm, am[-1])]
        print("  M =", m, "nonzero final-strip terms =", [(t,k) for t,k in terms if k])
```
