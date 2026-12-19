```python
from collections import Counter
from itertools import combinations, product
import numpy as np

# Direct residual-matching test on a reproducible subfamily.
# High labels 0..9 on each side; low labels 10..17 on each side.
cycles = [[(5*g+i, 5*g+(i+d)%5) for i in range(5) for d in (0, 1)]
          for g in range(2)]
triples = [tuple((i+d)%8 for d in range(3)) for i in range(8)]
triples += [(2, 4, 6), (3, 5, 7)]
orders = [tuple((a*i+b)%10 for i in range(10))
          for a in (1, 3, 7, 9) for b in range(10)]
full = (1 << 18) - 1
pc = np.fromiter((i.bit_count() for i in range(1 << 18)), dtype=np.uint8)
need = np.where((pc >= 1) & (pc <= 15), pc+3, 0)
unions = np.empty(1 << 18, dtype=np.uint32)

def expanding(rows):
    unions[0] = 0
    for i, row in enumerate(rows):
        n = 1 << i
        np.bitwise_or(unions[:n], row, out=unions[n:2*n])
    return bool(np.all(pc[unions] >= need))

def forced(rows, r, c):
    allowed = full ^ rows[r]
    adj = sorted((x & allowed for x in rows if not (x >> c) & 1),
                 key=int.bit_count)
    assert len(adj) == allowed.bit_count() == 13
    match = [-1]*18
    seen = 0
    def augment(i):
        nonlocal seen
        choices = adj[i]
        while choices & ~seen:
            b = (choices & ~seen) & -(choices & ~seen)
            seen |= b
            j = b.bit_length()-1
            if match[j] < 0 or augment(match[j]):
                match[j] = i
                return True
        return False
    for i in range(13):
        seen = 0
        if not augment(i):
            return False
    pairs = [(i, j) for j, i in enumerate(match) if i >= 0]
    assert len({i for i, j in pairs}) == 13 and all(adj[i] & (1 << j) for i, j in pairs)
    return True

direct = Counter()
survivors = []
for p, q in product(orders, repeat=2):
    rows = [0]*18
    for cyc in cycles:
        for r, c in cyc:
            rows[r] |= 1 << c
    rows[10], rows[11] = 1 << 10, 1 << 11
    for h in range(10):
        for l in triples[p[h]]:
            rows[10+l] |= 1 << h
        for l in triples[q[h]]:
            rows[h] |= 1 << (10+l)
    assert [v.bit_count() for v in rows] == [5]*10 + [4]*8
    assert [sum((v >> c) & 1 for v in rows) for c in range(18)] == [5]*10 + [4]*8
    if not expanding(rows):
        direct["failed expansion"] += 1
        continue
    for g, cyc in enumerate(cycles):
        hits = 0
        for r, c in cyc:
            hits += forced(rows, r, c)
            if hits == 2:
                break
        if hits == 2:
            direct[f"expanded; rejected on cycle {g}"] += 1
            break
    else:
        survivors.append(rows)
print("Direct sweep:", len(orders)**2, dict(direct), "survivors", len(survivors))
if survivors:
    print("First survivor, row masks:", survivors[0])

# Family-wide necessary-state enumeration, independent of the triple template.
# For a sole-crossing rectangle let W be its low rows and Z its low columns.
# State (w,z,m): their sizes and which of the two light edges have row in W.
# Expansion forces the complementary light edges to have column in Z.
states = [(w, z, m) for w, z, m in product(range(1, 6), range(1, 6), range(4))
          if w >= m.bit_count() and z >= (3 ^ m).bit_count()]
def transition(s, t, head):
    w, z, m = s
    v, y, n = t
    if head:
        # Disjoint row shores; three low rows adjacent to the head are unavailable.
        return (w+v <= 5 and not (m & n)
                and (7-z+(3^m).bit_count()) + (7-y+(3^n).bit_count()) <= 10)
    return (z+y <= 5 and not ((3^m) & (3^n))
            and (7-w+m.bit_count()) + (7-v+n.bit_count()) <= 10)

fwd = [Counter({s: 1 for s in states})]
for i in range(8):
    nxt = Counter()
    for s, count in fwd[-1].items():
        for t in states:
            if transition(s, t, i%2 == 0):
                nxt[t] += count
    fwd.append(nxt)
live = [set() for _ in range(9)]
live[8] = set(fwd[8])
for i in reversed(range(8)):
    live[i] = {s for s in fwd[i] if any(transition(s, t, i%2 == 0) for t in live[i+1])}
print("Single opened cycle: relaxed signature sequences", sum(fwd[-1].values()))
print("Possible (w,z) in path order:", [sorted({s[:2] for s in layer}) for layer in live])
head_unions = []
for i in (0, 2, 4, 6):
    head_unions.append(sorted({s[2] | t[2] for s in live[i] for t in live[i+1]
                               if transition(s, t, True)}))
print("Possible unions of light-row masks at the four internal heads:", head_unions)
assert head_unions == [[3]]*4
tally = Counter()
for (_, c), (_, d) in product(*cycles):
    internal_heads = set(range(10)) - {c, d}
    tally[sum(internal_heads.isdisjoint(T) for T in combinations(range(10), 3))] += 1
print("Available high-neighbor triples for a light-endpoint row -> opening pairs:", dict(tally))
```
