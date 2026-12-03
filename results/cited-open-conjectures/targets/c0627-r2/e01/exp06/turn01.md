```python
from collections import Counter, defaultdict
from itertools import combinations, product
from functools import reduce
from operator import xor
from math import comb, prod
import random

def carry_test(cols, r):
    m = len(cols)
    assert m == 2*r
    w = (4*r + 1).bit_length()
    parity = sum(1 << (w*i) for i in range(r+1))
    digits = [1 + sum(((g >> i) & 1) << (w*(i+1)) for i in range(r))
              for g in cols]
    sums = [0]
    for d in digits:
        sums += [a+d for a in sums]
    buckets = defaultdict(list)
    for mask, a in enumerate(sums):
        buckets[a & parity].append((a, mask))

    # For equal carries, a path using fewer padding zeros dominates.
    states = {j: (j, 0) for j in range(r+1)}
    seen = {}
    history = []
    n = 0
    while True:
        n += 1
        nxt = {}
        for c, (j, path) in states.items():
            for a, mask in buckets[c & parity]:
                z = (c+a) >> 1
                if z not in nxt or j < nxt[z][0]:
                    nxt[z] = (j, path | (mask << (m*(n-1))))
        states = nxt
        best = min((v for c, v in states.items() if c % (1 << w) == r),
                   default=None)
        if best is None:
            return ("MISS", n), history + [(n, len(states), None, None)]
        j, path = best
        q = 1 << n
        mult = tuple(sum(((path >> (t*m+i)) & 1) << t for t in range(n))
                     for i in range(m))
        assert j + sum(mult) == r*q and max(mult) < q
        assert all(sum(x*((g >> i) & 1) for x,g in zip(mult,cols)) % q == 0
                   for i in range(r))
        history.append((n, len(states), j, mult))
        if j == 0:
            return ("scales", n), history
        signature = frozenset((c,v[0]) for c,v in states.items())
        if signature in seen:
            return ("cycle", seen[signature], n), history
        seen[signature] = n

def indexed_count(cols, r, q):
    # Independent meet-in-the-middle count of indexed subsequences.
    def half(block):
        h = Counter()
        for x in product(range(q), repeat=len(block)):
            key = (sum(x), tuple(sum(a*((g >> i) & 1) for a,g in zip(x,block)) % q
                                 for i in range(r)))
            h[key] += prod(comb(q-1, a) for a in x)
        return h
    L, R = half(cols[:r]), half(cols[r:])
    return sum(comb(r,j)*v*R[r*q-j-s, tuple(-x % q for x in u)]
               for (s,u),v in L.items() for j in range(r+1))

base = [1,2,4,8] + [a|b for a,b in combinations([1,2,4,8],2)]
heights = [tuple(g | (((h >> i) & 1) << 4) for i,g in enumerate(base))
           for h in range(1024) if h.bit_count() % 2]

rng = random.Random(261021577)
sample = set()
while len(sample) < 1024:
    cols = tuple(sorted(rng.sample(range(1,32),10)))
    if reduce(xor, cols):
        sample.add(cols)

for label, family in [('all odd Boolean heights', heights),
                      ('distinct nonzero Boolean sample', sorted(sample))]:
    outcomes, profiles, examples = Counter(), Counter(), {}
    for cols in family:
        outcome, hist = carry_test(cols, 5)
        outcomes[outcome] += 1
        profiles[tuple(row[2] for row in hist)] += 1
        examples.setdefault(outcome, (cols, hist))
        if outcome[0] == 'MISS':
            print('CANDIDATE r=k=5, q=', 1 << outcome[1],
                  'column bitmasks=', cols, 'layers=', hist, flush=True)
            break
    print(label, 'outcomes=', sorted(outcomes.items()),
          'minimum-padding profiles=', sorted(profiles.items(), key=str), flush=True)
    for outcome, (cols, hist) in sorted(examples.items()):
        print('example', outcome, 'columns=', cols,
              '(n,reachable states,padding,multiplicities)=', hist, flush=True)
    cols = family[0]
    print('independent indexed counts:', cols,
          [(q, indexed_count(cols,5,q)) for q in (2,4)], flush=True)
```
