```python
from bisect import bisect_left
from collections import Counter, defaultdict
from math import comb
import numpy as np

n = 53
mask = (1 << n) - 1
T = 341 << 43
shifts = (1, 2, 4, 8, 16, 32)

def rank(x):
    for d in shifts:
        x = x ^ (x >> d)
    return x

def gray(r):
    return r ^ (r >> 1)

def rot(x):
    return ((x << 1) & mask) | (x >> (n - 1))

def minima(x):
    m = rank(x)
    for _ in range(1, n):
        x = rot(x)
        m = np.minimum(m, rank(x))
    return m

def splits(k, q):
    if q == 1:
        yield (k,)
    else:
        for i in range(k + 1):
            for rest in splits(k - i, q - 1):
                yield (i,) + rest

# Anchor at the zero starting an odd spacing. Up to the next such
# anchor the word is 01^(s-1) followed by some pairs (u,1).
def anchored_batches(s, q):
    k, rem = divmod(n - s*q, 2)
    assert k >= 0 and rem == 0
    bits = np.arange(1 << k, dtype=np.uint64)
    for lengths in splits(k, q):
        x = np.zeros_like(bits)
        j = 0
        for ell in lengths:
            x = (x << s) | ((1 << (s-1)) - 1)
            for _ in range(ell):
                x = (x << 2) | (((bits >> j) & 1) << 1) | 1
                j += 1
        assert j == k
        yield x

# Rank of the h-th one-odd minimum: suffix pairs (h_i, 1-h_i).
spread8 = [sum(((v >> i) & 1) << (2*i) for i in range(8)) for v in range(256)]

def one_list(s):
    k = (n-s)//2
    prefix = int("01"*((s-1)//2) + "0", 2) << (2*k)
    ones = ((1 << (2*k)) - 1)//3
    def at(h):
        p = spread8[h & 255] | (spread8[(h >> 8) & 255] << 16) | (spread8[h >> 16] << 32)
        return prefix | (p << 1) | (ones ^ p)
    return range(1 << k), at

base, one = one_list(11)
multiplicity = Counter()
for batch in anchored_batches(11, 3):
    multiplicity.update(map(int, minima(batch)))
assert len(multiplicity) == 22528
assert set(multiplicity.values()) == {3}
assert sum(multiplicity.values()) == comb(12, 2) * 2**10
inserted = sorted(multiplicity)
assert min(one(0), inserted[0]) >= T

# Each bin contains exactly the insertions with the same one-odd successor.
bins = defaultdict(list)
for r in inserted:
    j = bisect_left(base, r, key=one)
    assert j == len(base) or r < one(j)
    bins[j].append(r)

# Exact entrance query. A spacing odd and <9 forces a minimum below
# T9, so it suffices to find a predecessor >=T9 in the s=9 family.
T9 = 85 << 45
base9, one9 = one_list(9)
cut9 = bisect_left(base9, T, key=one9)
entrance_by_q = {1: (cut9, one9(cut9-1))}
for q in (3, 5):
    count = 0
    best = -1
    for batch in anchored_batches(9, q):
        m = minima(batch)
        below = m[m < T]
        count += below.size
        if below.size:
            best = max(best, int(below.max()))
    assert count % q == 0
    entrance_by_q[q] = (count//q, best)
pred = max(best for count, best in entrance_by_q.values())
assert T9 <= pred < T
first = min(one(0), inserted[0])
last = max(one(base[-1]), inserted[-1])

stats = defaultdict(Counter)
witnesses = {}

def orbit(x):
    for _ in range(n):
        yield x
        x = rot(x)

def check(a, b, label):
    assert a < b
    c = stats[label]
    c["pairs"] += 1
    c["nonunit_rank_gaps"] += int(b-a > 1)
    d = a ^ b
    if d & (d+1):
        A, B = gray(a), gray(b)
        distances = [(A ^ y).bit_count() for y in orbit(B)]
        c["displayed_fail"] += 1
        c["graph_fail"] += int(min(distances) > 1)
        kind = "graph" if min(distances) > 1 else "displayed_only"
        if kind not in witnesses:
            witnesses[kind] = (a, b, label, distances)

for j, rs in bins.items():
    if j:
        check(one(j-1), rs[0], "one_to_three")
    for a, b in zip(rs, rs[1:]):
        check(a, b, "three_to_three")
    if j < len(base):
        check(rs[-1], one(j), "three_to_one")

touched = sum(c["pairs"] for c in stats.values())
remaining = len(base) + len(inserted) - 1 - touched
assert remaining == len(base)-1-sum(0 < j < len(base) for j in bins)
check(pred, first, "entrance")
check(last, rank(mask), "to_constant")

print("T9, T:", T9, T)
print("s=9 necklaces below T: q -> (distinct count, greatest rank):", entrance_by_q)
print("tail counts (one, three, total):", len(base), len(inserted), len(base)+len(inserted))
print("occupied insertion bins:", len(bins), "largest bin:", max(map(len, bins.values())))
print("internal edges touching insertions:", touched, "remaining one-to-one edges:", remaining)
for label, c in stats.items():
    print(label, {k: c[k] for k in ("pairs", "nonunit_rank_gaps", "displayed_fail", "graph_fail")})
for name, r in (("entrance predecessor", pred), ("tail first", first), ("tail last", last)):
    assert min(map(rank, orbit(gray(r)))) == r
    print(name, "rank:", r, "word:", format(gray(r), "053b"))
print("entrance rank XOR:", pred ^ first, "displayed distance:", (gray(pred)^gray(first)).bit_count())
for kind, (a, b, label, distances) in witnesses.items():
    print("WITNESS", kind, label, a, b)
    for r in (a, b):
        print(format(gray(r), "053b"), "rotation ranks:", list(map(rank, orbit(gray(r)))))
    print("all 53 relative distances:", distances)
```
