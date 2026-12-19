```python
from itertools import combinations, permutations
from collections import Counter
import time

# Sort the ten weights in descending order and normalize column 1 to +.
# Each projection onto column 1 and any four of columns 2..6 is heavy:
# its sorted column indices are componentwise <= those of its complement.
# Enumerate ALL possible 13-row prefixes on these six columns, up to
# translations and permutations of the five nonconstant coordinates.
start = time.monotonic()
n = 13
edges = list(combinations(range(n), 2))
full = (1 << 4096) - 1
# Bits of a 4096-bit integer index all possible new columns (row 0 fixed).
colbits = [0]
for k in range(12):
    run = 1 << k
    colbits.append(((1 << run) - 1) * (full // ((1 << (2*run)) - 1)) << run)
eq = [full ^ (colbits[i] ^ colbits[j]) for i, j in edges]
incompat = {}
for i, (a, b) in enumerate(edges):
    for j in range(i):
        c, d = edges[j]
        if a != c and a != d and b != c and b != d:
            incompat[j, i] = full ^ (eq[i] & eq[j])

def permitted_extension(rows, mask):
    same = [e for e, (i, j) in enumerate(edges) if not ((rows[i] ^ rows[j]) & mask)]
    ans = full
    for t, e in enumerate(same):
        for f in same[:t]:
            ans &= incompat.get((f, e), full)
    return ans

def extend(rows, m, c):
    return tuple(sorted(x | ((((c << 1) >> i) & 1) << m) for i, x in enumerate(rows)))

def perm_maps(m):
    return [tuple(sum(((x >> j) & 1) << p[j] for j in range(m)) for x in range(1 << m))
            for p in permutations(range(m))]

def normalize(rows, m):
    v = sum((sum((x >> j) & 1 for x in rows) > 6) << j for j in range(m))
    return tuple(sorted(x ^ v for x in rows))

p4, p5 = perm_maps(4), perm_maps(5)
seen4, seen5, reps5 = set(), set(), []
basecounts, outcounts = Counter(), Counter()
for mult in (1, 2, 3):
    size = 14 - mult
    for support in combinations(range(16), size):
        for pivot in (support[:1] if mult == 1 else support):
            rows = normalize(support + (pivot,) * (mult - 1), 4)
            if rows in seen4:
                continue
            seen4.update(tuple(sorted(p[x] for x in rows)) for p in p4)
            basecounts[mult] += 1
            allow = full
            for j in range(4):
                allow &= permitted_extension(rows, 15 ^ (1 << j))
                if not allow:
                    break
            while allow:
                low = allow & -allow
                allow ^= low
                ys = normalize(extend(rows, 4, low.bit_length() - 1), 5)
                if ys not in seen5:
                    seen5.update(tuple(sorted(p[x] for x in ys)) for p in p5)
                    reps5.append(ys)
                    outcounts[max(Counter(ys).values())] += 1
print("six-column base orbits by largest five-column occupancy:", dict(basecounts))
print("six-column survivors by largest six-column occupancy:", dict(outcounts),
      "total", len(reps5), "seconds", round(time.monotonic() - start, 2), flush=True)

# On columns 2..7, all four-coordinate projections except possibly {4,5,6,7}
# are forced heavy after adjoining column 1. The exceptional set can be
# identified after permuting coordinates. In addition every six-column
# projection must avoid disjoint collisions: its four-column complement
# always has disjoint collisions (13 rows in only 8 antipodal classes).
# Count possible seventh columns exactly, before quotienting their symmetries.
hist = Counter()
example = None
for rows in reps5:
    zero_fail, one_fail = full, 0
    for triple in combinations(range(5), 3):
        ok = permitted_extension(rows, sum(1 << j for j in triple))
        one_fail = (one_fail & ok) | (zero_fail & (full ^ ok))
        zero_fail &= ok
    for fails, allow in enumerate((zero_fail, one_fail)):
        while allow:
            low = allow & -allow
            allow ^= low
            ys = extend(rows, 5, low.bit_length() - 1)
            bins = Counter(min(x, 63 ^ x) for x in ys)
            if sum(v // 2 for v in bins.values()) <= 1:
                hist[fails] += 1
                if example is None:
                    example = ys
print("seventh-column extensions by number of exceptional projections:", dict(hist))
print("first surviving seven-column prefix (six-bit rows):", example)
print("seconds", round(time.monotonic() - start, 2))
```
