```python
from functools import lru_cache
from math import gcd
from random import Random

# Independent upper certificate for the one Z/15 core not yet covered
# by a binary code. Fix the columns on B to a basis: any solution can
# be put in this form by an invertible change of coordinates.
n = 15
B = (8, 9, 11, 13, 14)
blocks = [tuple((x+t) % n for x in B) for t in range(n)]
incident = [[t for t,b in enumerate(blocks) if j in b] for j in range(n)]
ALL = (1 << 32) - 1

@lru_cache(maxsize=65536)
def extend(span, x):
    assert not (span >> x) & 1
    s, result = span, span
    while s:
        bit = s & -s
        result |= 1 << ((bit.bit_length()-1) ^ x)
        s -= bit
    return result

cols = [0]*n
initial = [1]*n
for i,j in enumerate(B):
    cols[j] = 1 << i
    for t in incident[j]:
        initial[t] = extend(initial[t], cols[j])

rng = Random(1025)
nodes = 0

def search(spans, left, limit):
    global nodes
    if not left:
        assert all(s == ALL for s in spans)
        return tuple(cols)
    if nodes >= limit:
        return None
    nodes += 1
    choices = []
    for j in left:
        forbidden = 0
        for t in incident[j]:
            forbidden |= spans[t]
        opts = ALL ^ forbidden
        if not opts:
            return None
        choices.append((opts.bit_count(), j, opts))
    k = min(c[0] for c in choices)
    _, j, opts = rng.choice([c for c in choices if c[0] == k])
    values = [x for x in range(1,32) if (opts >> x) & 1]
    rng.shuffle(values)
    remaining = tuple(p for p in left if p != j)
    for x in values:
        cols[j] = x
        new = spans.copy()
        for t in incident[j]:
            new[t] = extend(spans[t], x)
        result = search(new, remaining, limit)
        if result is not None:
            return result
        if nodes >= limit:
            break
    return None

missing = None
for attempt in range(100):
    missing = search(initial, tuple(j for j in range(n) if j not in B), nodes+2000)
    if missing is not None:
        break
print("B, repaired columns, search nodes:", B, missing, nodes, flush=True)

Bs = [
    (8,9,12,13,14), B, (7,9,12,13,14), (7,9,11,12,14),
    (6,9,11,13,14), (6,9,11,12,14), (6,9,10,11,14),
    (6,8,11,13,14), (5,8,10,13,14),
]
def powers(g):
    a = [1]
    while len(a) < n:
        x = a[-1] << 1
        a.append(x ^ (g if x & 32 else 0))
    return a

certified = hits = 0
for i,b in enumerate(Bs):
    if i == 1:
        if missing is None:
            print("core 1 retains its exact placement-mask exclusion")
            continue
        columns = missing
    else:
        columns = powers(47 if i == 4 else 43)
        u = 8 if i == 4 else 7 if i == 7 else 1
        if i == 4:
            columns[5],columns[10] = columns[10],columns[5]
        assert gcd(u,n) == 1
        columns = [columns[u*j % n] for j in range(n)]
    words = [sum(1 << j for j,c in enumerate(columns) if (a&c).bit_count()%2)
             for a in range(32)]
    translates = [sum(1 << ((x+t)%n) for x in b) for t in range(n)]
    assert words[0] == 0 and len(set(words)) == 32
    assert all(w & t for w in words[1:] for t in translates)
    certified += 1
    hits += 31*15
print("certified cores, exact nonzero-word/translate hits, cosets per core:",
      certified, hits, (1 << n)//32)
```
