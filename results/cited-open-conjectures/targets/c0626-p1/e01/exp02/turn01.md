```python
from collections import Counter
from itertools import product
from math import comb, factorial, prod

def search(q, target, deletions, cases, groups):
    cap = q - 1
    slots = 2 * sum(size for _, size, _ in groups)
    full = slots * cap
    width = full + 1  # Polynomial coefficient <= 2**full: no inter-field carries.
    field = (1 << width) - 1
    mask = (1 << (width * (target + 1))) - 1

    # Bit field j counts indexed choices of length j, not just distinct multisets.
    local = {}
    for a, b in product(range(cap + 1), repeat=2):
        p = [0] * q
        for x, y in product(range(a + 1), range(b + 1)):
            p[(x - y) % q] += (comb(a, x) * comb(b, y)) << (width * (x + y))
        local[a, b] = tuple(p)

    options = sorted((2 * cap - a - b, (a, b)) for a, b in local)
    blocks = []
    for _, size, residues in groups:
        rows = [[] for _ in range(deletions + 1)]

        def make(start, pairs, cost, polys):
            if len(pairs) == size:
                weight = factorial(size) // prod(factorial(n) for n in Counter(pairs).values())
                rows[cost].append((pairs, weight, tuple(polys[r % q] for r in residues)))
                return
            for i in range(start, len(options)):
                d, pair = options[i]
                if cost + d * (size - len(pairs)) > deletions:
                    break
                make(i, pairs + (pair,), cost + d,
                     tuple((x * y) & mask for x, y in zip(polys, local[pair])))

        make(0, (), 0, (1,) * q)
        blocks.append(rows)

    histogram = Counter()
    reps = 0
    best = None
    best_rows = best_counts = None

    def scan(i, left, polys, weight, assignment):
        nonlocal reps, best, best_rows, best_counts
        last = i == len(blocks) - 1
        for d in ([left] if last else range(left + 1)):
            for pairs, mult, block in blocks[i][d]:
                if not last:
                    scan(i + 1, left - d, tuple((x * y) & mask for x, y in zip(polys, block)),
                         weight * mult, assignment + (pairs,))
                    continue
                counts = tuple(((x * y) >> (target * width)) & field for x, y in zip(polys, block))
                reps += 1
                histogram[sum(c > 0 for c in counts)] += weight * mult
                total = sum(counts)
                if best is None or total < best:
                    best, best_rows, best_counts = total, assignment + (pairs,), counts

    scan(0, deletions, (1,) * len(cases), 1, ())
    expected = sum((-1)**j * comb(slots, j) *
                   comb(deletions - j * (cap + 1) + slots - 1, slots - 1)
                   for j in range(deletions // (cap + 1) + 1))
    assert sum(histogram.values()) == expected

    # Independently recompute the extremizer using ordinary integer arrays.
    check = []
    for h in range(len(cases)):
        ways = [1] + [0] * target
        for (_, _, residues), pairs in zip(groups, best_rows):
            for a, b in pairs:
                nxt = [0] * (target + 1)
                for x, y in product(range(a + 1), range(b + 1)):
                    if (x - y - residues[h]) % q:
                        continue
                    length, w = x + y, comb(a, x) * comb(b, y)
                    for j in range(length, target + 1):
                        nxt[j] += ways[j - length] * w
                ways = nxt
        check.append(ways[target])
    assert tuple(check) == best_counts
    print(f"q={q} length={full-deletions} target={target} labeled_capacity_tables={expected} representatives={reps}")
    print("number of viable bridge cases -> labeled capacity tables:", sorted(histogram.items()))
    print("minimum indexed N =", best, "; counterexample tables =", histogram[0])
    print("minimizing remaining capacities (+,-):", [(g[0], row) for g, row in zip(groups, best_rows)])
    print("bridge residues -> indexed counts at minimizer:", list(zip(cases, best_counts)), flush=True)

uv = list(product(range(3), repeat=2))
search(3, 15, 7, uv, [
    ("e1,e4,e7", 3, [-u-v for u, v in uv]),
    ("e2,e5", 2, [-u-2*v for u, v in uv]),
    ("e3,e6", 2, [-u for u, v in uv]),
    ("u", 1, [u for u, v in uv]),
    ("v", 1, [v for u, v in uv]),
])
t = list(range(9))
search(9, 45, 11, t, [
    ("e1,e2,e3,e4", 4, [-s for s in t]),
    ("e5", 1, [-3*s for s in t]),
    ("(1,1,1,1,3)", 1, t),
])
```
