```python
from itertools import combinations_with_replacement
from collections import Counter

def mask(xs):
    return sum(1 << x for x in set(xs))

def tables(q):
    E = [[x for x in range(q) if m >> x & 1] for m in range(1 << q)]
    add = [[mask(x ^ y for x in a for y in b) for b in E] for a in E]
    types = sorted({mask((u, v, u ^ v)) for u in range(q) for v in range(q)})
    Fs = Counter()
    for F in combinations_with_replacement(range(q), 8):
        d = [1] + [0]*8
        for x in F:
            for j in range(8, 0, -1):
                d[j] |= add[d[j-1]][1 << x]
        Fs[tuple(d[::2])] += 1
    return add, types, Fs

# Fix two copies of a rank-2 type with plane U. Selecting a pair in
# each fills U. In H/U count only witnesses of the following sizes:
# b=8: 4 shared; b=10: 6 shared, 4 plus one pair, or 2 plus two pairs.
# Any larger even n uses b=8 or 10 congruent to n mod 4. After reserving
# the indicated triples, at least n-b other triples can be grouped into
# equal-type pairs (at most three leftovers). Only (n-b)/2 are needed.
add, types, Fs = tables(8)
hist8, hist10 = Counter(), Counter()
for (_, two, four, six, eight), weight in Fs.items():
    hist8[bool(four & 1)] += weight
    for p, q in combinations_with_replacement(types, 2):
        attainable = six | add[four][p | q] | add[two][add[p][q]]
        hist10[bool(attainable & 1)] += weight
print("anchored short: origin reached in H/U (all shared multisets; no orbit reduction)")
print("base 8:", dict(hist8), "base 10:", dict(hist10))

# For long witnesses project H onto H/K with K any 3-space. Cancel
# equal-type pairs of triples. The odd number n-3 leaves 1 or 3 single
# triples. Take 6 shared and use all, or 8 shared and omit one singleton.
add, types, Fs = tables(4)
for r in (1, 3):
    hist = Counter()
    for ps in combinations_with_replacement(types, r):
        all_used, omit = 1, 0
        for p in ps:
            all_used, omit = add[all_used][p], add[omit][p] | all_used
        for (_, two, four, six, eight), weight in Fs.items():
            D = add[six][all_used] | add[eight][omit]
            hist[bool(D & 1)] += weight
    print("long: kernel hit, remaining triples", r, dict(hist))

# Without a repeated rank-2 type there are <=2 such singletons. If F
# has affine rank <=2, every direction of F is an EXACTLY two-term sum.
# This lets one freely use or omit either singleton and pad with zero pairs.
low = Counter()
for (_, two, four, six, eight), weight in Fs.items():
    low[two == (1 | two | four | six | eight)] += weight
print("affine rank <=2: exact two-term layer equals direction space:", dict(low))
```
