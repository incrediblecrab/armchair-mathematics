```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import xor

def mask(xs):
    return sum(1 << x for x in set(xs))

# A 3-space in H is the kernel of a quotient onto F_2^2.
# Test whether every long layer meets that kernel, including when
# projecting a pair type makes its two generators dependent.
V = range(4)
add = [[mask(x ^ y for x in V for y in V if a >> x & 1 and b >> y & 1)
        for b in range(16)] for a in range(16)]
types = sorted({mask((u, v, u ^ v)) for u in V for v in V})
shared = Counter()
for F in combinations_with_replacement(V, 8):
    total = reduce(xor, F)
    six = mask(total ^ x ^ y for x, y in combinations(F, 2))
    shared[six, 1 << total] += 1

for n in (8, 10, 12):
    private = Counter()
    for ps in combinations_with_replacement(types, n - 3):
        if len(set(ps)) > 3:
            continue
        all_used, omit_one = 1, 0
        for p in ps:
            omit_one, all_used = add[omit_one][p] | all_used, add[all_used][p]
        private[all_used, omit_one] += 1
    hist = Counter()
    for (six, eight), a in shared.items():
        for (all_used, omit_one), b in private.items():
            D = add[six][all_used] | add[eight][omit_one]
            hist[bool(D & 1), D.bit_count()] += a*b
    print("n", n, "quotient fibres", sum(hist.values()),
          "long layer (contains 0, size):", sorted(hist.items()))

# Independent check directly on indexed terms, without pair-type compression.
# Same private type (u,v)=(1,2) throughout; private coordinates start at bit 5.
def exact(F):
    terms = list(F)
    for i in range(5):
        e = 1 << (5+i)
        terms.extend((e, e ^ 1, e ^ 2))
    d = [Counter() for _ in range(17)]
    d[0][0] = 1
    for i, g in enumerate(terms):
        for k in range(min(i+1, 16), 0, -1):
            for x, c in d[k-1].items():
                d[k][x ^ g] += c
    return [[d[k][x] for x in range(32)] for k in (8,16)]

A, D = exact([0]*8)
B, E = exact([0]*5 + [4,8,16])
for name, counts in zip(("L0(8)", "L0(16)", "L1(8)", "L1(16)"), (A,D,B,E)):
    print(name, f"{mask(x for x,c in enumerate(counts) if c):#010x}")
split = [sum(x*y for x,y in zip(A,E)), sum(x*y for x,y in zip(D,B))]
print("indexed N24 by split (8,16), (16,8):", split, "total:", sum(split))
```
