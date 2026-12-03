```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import comb, prod

orders = sorted(set(permutations((1, 1, 2, 2, 3, 4))))

def choose(n, r):
    return comb(n, r) if n >= r else 0

def endpoint_counts(s, K):
    cells = [(i, j) for i in range(s) for j in range(i, s)]
    n = len(cells)
    bits = {c: 1 << h for h, c in enumerate(cells)}
    pred = [bits.get((i-1, j), 0) | bits.get((i, j-1), 0) for i, j in cells]
    mark = cells.index((0, s-1))
    profiles = Counter()

    def extend(mask, word):
        if len(word) == n:
            p = word.index(mark)
            drops = [a > b for a, b in zip(word, word[1:])]
            profiles[p, sum(drops[:p]), sum(drops[p:])] += 1
            return
        for h, parents in enumerate(pred):
            bit = 1 << h
            if not (mask & bit) and mask & parents == parents:
                extend(mask | bit, word + (h,))

    extend(0, ())
    V = [[]]
    for k in range(1, K+1):
        # Sorting by (entry, row-major label) gives a unique linear extension.
        # Its descents require strict rises; fix the marked entry at y.
        V.append([
            sum(mult * choose(y-1-b+p, p) * choose(k-y-c+n-1-p, n-1-p)
                for (p, b, c), mult in profiles.items())
            for y in range(1, k+1)
        ])
        assert sum(V[k]) * prod(i+j+1 for i,j in cells) == prod(k+i+j for i,j in cells)
    return V, sum(profiles.values())

def linear(values, d):
    result = Fraction(0)
    for j in range(1, d+2):
        values = [b-a for a,b in zip(values, values[1:])]
        if j <= d:
            result += Fraction((-1)**(j-1) * values[0], j)
        else:
            assert values == [0]
    return result

def check(s):
    d = 19 + s*(s+1)//2
    K = d+1
    V, extensions = endpoint_counts(s, K)

    @cache
    def attached(m, h):
        # m ribbon cells above the marked entry, with h forced strict rises.
        return tuple(sum(v * choose(k-y+m-h, m) for y,v in enumerate(row, 1))
                     for k,row in enumerate(V))

    @cache
    def detached(m, h):
        # h rows forming one chain, with h-1 strict rises.
        return tuple(choose(k+m-h, m) for k in range(K+1))

    L = linear(attached(19, 6), d)
    polynomials = set()
    two_label = {}
    for order in orders:
        vals = [0]*(K+1)
        for mask in range(64):
            # Inclusion-exclusion: selected junctions violate upper-left <= lower-right.
            blocks = [[]]
            for j, a in enumerate(reversed(order)):
                if not (mask & (1 << j)):
                    blocks.append([])
                blocks[-1].append(a+1)
            factors = [attached(sum(blocks[0]), len(blocks[0]))]
            factors += [detached(sum(b), len(b)) for b in blocks[1:]]
            sign = (-1)**mask.bit_count()
            for k, entries in enumerate(zip(*factors)):
                vals[k] += sign * prod(entries)
        assert vals[:2] == [0, 1] and linear(vals, d) == L
        polynomials.add(tuple(vals))
        two_label[order] = vals[2]

    print("s, staircase extensions, all-reversed linear term:", s, extensions, L)
    print("distinct full polynomials:", len(polynomials), "out of", len(orders))
    for f in (min, max):
        k = f(two_label.values())
        print(f.__name__, "two-label count:", k, "example order:",
              next(a for a in orders if two_label[a] == k))

for s in (4, 5):
    check(s)
```
