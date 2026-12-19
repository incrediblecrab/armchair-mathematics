```python
from collections import Counter
from itertools import combinations, product
from math import comb, factorial, prod

# Outside types 0,1,2,3 mean neither, first only, second only, both.
# Swapping the ordered cover interchanges counts 1 and 2.
def key(bit, counts):
    a, b, c, e = counts
    return (bit, a, min(b, c), max(b, c), e)

def representative(K):
    bit, *counts = K
    E = {(0, 1)} if bit else set()
    z = 2
    for mask, count in enumerate(counts):
        for _ in range(count):
            E.update((i, z) for i in (0, 1) if mask & (1 << i))
            z += 1
    return z, E

def classify(K, d):
    n, E = representative(K)
    deg = [sum(v in edge for edge in E) for v in range(n)]
    if not E or max(deg) == len(E):
        return "cover<=1"
    if max(deg) > d:
        return "degree>d"
    if min(deg) == 0:
        return "isolated column"
    return "retained"

total = Counter()
by_s = {}
cover_stats = Counter()
for s in range(4, 9):
    # Independent labeled generation: every graph with this marked cover
    # is exactly one cover-edge bit and a word of length s on four letters.
    fibers = Counter()
    for word in product(range(4), repeat=s):
        counts = tuple(word.count(i) for i in range(4))
        for bit in (0, 1):
            fibers[key(bit, counts)] += 1

    canonical = set()
    for a in range(s + 1):
        for b in range(s - a + 1):
            for c in range(s - a - b + 1):
                e = s - a - b - c
                for bit in (0, 1):
                    total["ordered"] += 8
                    canonical.add(key(bit, (a, b, c, e)))
    assert set(fibers) == canonical
    row = Counter()
    for K in sorted(canonical):
        bit, a, b, c, e = K
        assert fibers[K] == (1 + (b != c)) * factorial(s) // prod(
            factorial(x) for x in (a, b, c, e))
        n, E = representative(K)
        recovered = Counter(sum(1 << i for i in (0, 1) if (i, z) in E)
                            for z in range(2, n))
        assert key(int((0, 1) in E), tuple(recovered[i] for i in range(4))) == K
        covers = [set(p) for p in combinations(range(n), 2)
                  if all(set(edge) & set(p) for edge in E)]
        assert {0, 1} in covers
        for d in range(1, 9):
            reason = classify(K, d)
            row[reason] += 1
            if reason == "isolated column":
                # A root-row marked witness must use s of the s+2 columns.
                # Its omitted pair covers J and contains every column hit by
                # that row. An isolate of J in no pair is thus isolated in F.
                isolates = {v for v in range(n) if all(v not in edge for edge in E)}
                assert isolates and all(not (p & isolates) for p in covers)
            elif reason == "retained":
                cover_stats[len(covers)] += 1
    assert sum(fibers.values()) == 2 * 4**s
    by_s[s] = dict(row)
    total.update(row)
    total["canonical"] += len(canonical) * 8

print("by s:", by_s)
print("totals:", dict(total))
print("retained shards by number of possible root-witness omission pairs:", dict(sorted(cover_stats.items())))
assert (total["ordered"], total["canonical"], total["cover<=1"], total["degree>d"],
        total["isolated column"], total["retained"]) == (7360, 4336, 600, 1832, 1445, 459)
```
