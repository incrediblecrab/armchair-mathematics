```python
from itertools import product, combinations
from collections import defaultdict, Counter
from functools import reduce
from operator import or_
import random
import numpy as np

def projected(m, q):
    def halves(offset):
        for h in product(*(range(n + 1) for n in m[offset:offset+4])):
            yield h, (sum(h), *(sum(t for i, t in enumerate(h)
                                     if (i + offset) & (1 << j)) % q
                                 for j in range(3)))
    right = defaultdict(list)
    for h, key in halves(4):
        right[key].append(h)
    for h, (s, a, b, c) in halves(0):
        for g in right.get((3*q-s, -a % q, -b % q, -c % q), ()):
            yield h + g

# Mixed labels: arbitrary two bits on every indexed copy of the q=4 seed.
m = (2,) + (3,)*7
starts = np.cumsum((0,) + m).tolist()
choices = [[tuple(sum(1 << i for i in C)
                  for C in combinations(range(starts[v], starts[v+1]), k))
            for k in range(n+1)] for v, n in enumerate(m)]
patterns = list(projected(m, 4))
F = [sum(t) for x in patterns for t in product(*(choices[v][k] for v,k in enumerate(x)))]
random.Random(724181).shuffle(F)
print("q4 seed: projected count patterns, indexed masks:", len(patterns), len(F))

# First-bit colorings up to permutations of identical projected copies and
# addition of an affine Boolean function of v. The four named odd rows
# are affinely independent, so their majorities can independently be set to 0.
anchors = (1, 2, 3, 4)
assert len({tuple((a & (8|v)).bit_count()%2 for v in anchors) for a in range(16)}) == 16
domains = [range(n//2+1 if v in anchors else n+1) for v,n in enumerate(m)]
hist = Counter()
for counts in product(*domains):
    A = sum(((1 << a)-1) << starts[v] for v,a in enumerate(counts))
    piv = {}
    examined = 0
    for f in F:
        if (f & A).bit_count() & 1:
            continue
        examined += 1
        # The second bit must sum to 1 on every first-bit-zero mask.
        row = (f << 1) | 1
        while row > 1:
            j = row.bit_length()
            if j not in piv:
                piv[j] = row
                break
            row ^= piv[j]
        if row == 1:
            hist[examined] += 1
            break
    else:
        B = 0
        for j,r in sorted(piv.items()):
            if ((r >> 1) & B).bit_count()%2 != (r & 1):
                B |= 1 << (j-2)
        assert not any((f&A).bit_count()%2 == (f&B).bit_count()%2 == 0 for f in F)
        print("COUNTEREXAMPLE q4 rows:", [[((A>>i)&1, (B>>i)&1)
              for i in range(starts[v],starts[v+1])] for v in range(8)])
        break
print("q4 inconsistent first-bit systems:", sum(hist.values()),
      "maximum equations needed:", max(hist, default=0))

# q=8, all one-label tables having no 8 identical copies at a vertex.
# A table with an 8-zero is already excluded: twice apply Lemma 2.1 to
# 4q-1 terms outside disjoint q-zeros, as in Lemma 3.16, with D=3q.
q = 8
X = np.array(list(projected((7,)*8, q)), dtype=np.int16)
P = ((X % 2) @ (1 << np.arange(8))).astype(int)
E = X[P == 0]
free = (3, 5, 6, 7)
maps = [sum(1 << v for j,v in enumerate(free) if a & (1<<j)) for a in range(1,16)]
planes = sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(maps,2)})
assert len(planes) == 35
def deficits(total, n):
    if n == 1:
        if 0 <= total <= 7:
            yield (total,)
        return
    for a in range(max(0,total-7*(n-1)), min(7,total)+1):
        for t in deficits(total-a, n-1):
            yield (a,) + t

stats = Counter()
examples = []
for d in deficits(9,8):
    m8 = 7 - np.array(d)
    stats["profiles"] += 1
    if np.any(np.all(E <= m8, axis=1)):
        stats["even_witness"] += 1
        continue
    ps = set(P[np.all(X <= m8, axis=1)].tolist())
    for a,b,_ in planes:
        if not any((a&p).bit_count()%2 == (b&p).bit_count()%2 == 0 for p in ps):
            stats["bad_profile_map"] += 1
            if len(examples) < 3:
                examples.append((m8.tolist(), a, b))
print("q8 one-label: projected patterns, even patterns, rank-2 maps:", len(X),len(E),len(planes))
print("q8:", dict(stats), "candidates (row sizes, bit masks):", examples)
```
