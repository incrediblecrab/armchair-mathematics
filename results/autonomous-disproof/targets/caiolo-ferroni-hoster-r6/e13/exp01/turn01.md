```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def subsets_of_size(s, k):
    return (sum(c) for c in combinations(bits(s), k))

patterns = ((3,), (2, 1), (1, 2), (1, 1, 1))
totals = Counter()
by_pattern = defaultdict(Counter)

def check(q, n, name):
    E = (1 << n) - 1
    if q[E] != 3 or any(q[E ^ b] != 3 for b in bits(E)):
        return
    s = n - 3
    nr = [a.bit_count() + q[E ^ a] - 3 for a in range(E + 1)]
    flats = [[] for _ in range(s + 1)]
    cl = []
    for a in range(E + 1):
        outside = tuple(bits(E ^ a))
        if all(nr[a | b] > nr[a] for b in outside):
            flats[nr[a]].append(a)
        cl.append(a | sum(b for b in outside if q[a | b] == q[a]))
    qflats = sorted(set(cl))
    covers = {a: [b for b in flats[i+1] if a & b == a]
              for i in range(s) for a in flats[i]}
    actual = Counter()
    def visit(a, i, jumps, positions):
        if i == s:
            actual[jumps, positions] += 1
            return
        for b in covers[a]:
            layer = b ^ a
            hi, lo = cl[E ^ a], cl[E ^ b]
            assert q[hi] - q[lo] == layer.bit_count() - 1
            if hi == lo:
                visit(b, i+1, jumps, positions)
            else:
                visit(b, i+1, jumps + ((hi, lo, layer),), positions + (i+1,))
    visit(0, 0, (), ())

    predicted = Counter()
    def synth(hi, jumps, extras):
        if hi == cl[0]:
            for h in combinations(range(1, s+1), len(jumps)):
                free = 0
                count = factorial(hi.bit_count())
                for j, (pos, e) in enumerate(zip(h, extras), 1):
                    slots = pos - j - free
                    if slots < e:
                        count = 0
                        break
                    count *= comb(slots, e) * factorial(e)
                    free += e
                if count:
                    predicted[jumps, h] = count
            return
        for lo in qflats:
            if lo == hi or lo & hi != lo:
                continue
            d = q[hi] - q[lo]
            for C in subsets_of_size(hi ^ lo, d+1):
                if all(q[lo | (C ^ b)] == q[hi] for b in bits(C)):
                    synth(lo, jumps + ((hi, lo, C),),
                          extras + ((hi ^ lo).bit_count() - d - 1,))
    synth(E, (), ())
    assert actual == predicted, (name, (actual-predicted).most_common(1),
                                (predicted-actual).most_common(1))
    totals['matroids'] += 1
    totals['flats_of_dual'] += sum(map(len, flats))
    seen = set()
    for (jumps, h), multiplicity in actual.items():
        p = tuple(q[hi]-q[lo] for hi, lo, C in jumps)
        assert p in patterns
        seen.add(p)
        by_pattern[p]['keys'] += 1
        by_pattern[p]['chains'] += multiplicity
    for p in seen:
        by_pattern[p]['matroids'] += 1

# GL(3,2) acts on multisets of F_2^3 columns, with zero columns allowed.
actions = []
for a in range(1, 8):
    for b in range(1, 8):
        for c in range(1, 8):
            f = (0, a, b, a^b, c, a^c, b^c, a^b^c)
            if len(set(f)) == 8:
                actions.append(f)
rank_support = []
for mask in range(256):
    span = {0}
    for v in range(8):
        if mask >> v & 1:
            span |= {x ^ v for x in span}
    rank_support.append(len(span).bit_length()-1)

for n in (7, 8, 9):
    seen = set()
    before = totals.copy()
    for cols in combinations_with_replacement(range(8), n):
        if cols in seen:
            continue
        seen.update(tuple(sorted(f[v] for v in cols)) for f in actions)
        masks = [0] * (1 << n)
        for t in range(1, 1 << n):
            b = t & -t
            masks[t] = masks[t ^ b] | (1 << cols[b.bit_length()-1])
        check([rank_support[m] for m in masks], n, cols)
    print("binary n =", n, dict(totals-before), flush=True)

# Also include nonbinary simplifications U_{3,k}, with loops and parallel classes.
for cols in [(1,2,3,4,5,6,7), (0,1,1,2,2,3,4,5), (1,1,2,2,3,3,4,5,6)]:
    n = len(cols)
    q = [min(3, len({cols[b.bit_length()-1] for b in bits(t)} - {0}))
         for t in range(1 << n)]
    check(q, n, cols)

print("total", dict(totals))
for p in patterns:
    print("forward pattern", p, dict(by_pattern[p]))
```
