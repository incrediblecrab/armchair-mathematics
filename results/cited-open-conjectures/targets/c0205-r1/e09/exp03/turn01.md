```python
from collections import Counter, defaultdict
from itertools import combinations, product

I = range(5)
FULL = (1 << 10) - 1
tests = [s for r in range(4) for s in combinations(range(20), r)]
assert len(tests) == 1351

# Local labels: x_i = i, y_i = 5+i. Index triples of internal y->x arcs by margins.
triples = defaultdict(list)
for edges in combinations(product(I, I), 3):
    rows = tuple(sum(y == i for y, x in edges) for i in I)
    cols = tuple(sum(x == i for y, x in edges) for i in I)
    triples[rows, cols].append(tuple((5+y, x) for y, x in edges))

def blocks(swap):
    non0, non1 = (1, 2, 3, 4), (0, 2, 3, 4)
    for a, b, c, d in product(non0, non1, non0, non1):
        xx = [(i, j) for i in I for j in I
              if i != j and (i, j) not in ((0, a), (1, b))]
        yy = [(5+i, 5+j) for i in I for j in I
              if i != j and (i, j) not in ((c, 0), (d, 1))]
        xy = [(0, 5+swap), (1, 5+(1-swap))]
        rows = tuple((i == 0) + (i == c) + (i == d) for i in I)
        cols = tuple((i == 0) + (i == a) + (i == b) for i in I)
        for yx in triples[rows, cols]:
            out, inc = [0]*10, [0]*10
            for u, v in xx + yy + xy + list(yx):
                out[u] |= 1 << v
                inc[v] |= 1 << u
            assert all(out[i].bit_count() == inc[5+i].bit_count() == 4 for i in I)
            assert all(inc[i].bit_count() + (i != 0) == 5 for i in I)
            assert all(out[5+i].bit_count() + (i != 0) == 5 for i in I)
            yield out, inc

def covers(adj, live, seeds):
    seen = todo = live & seeds
    while todo and seen != live:
        bit = todo & -todo
        todo ^= bit
        new = adj[bit.bit_length()-1] & live & ~seen
        seen |= new
        todo |= new
    return seen == live

def scan(swap):
    base = 10*swap
    jobs = []
    for j, s in enumerate(tests):
        local = {v-base for v in s if base <= v < base+10}
        if len(local) < 2:
            continue
        other = {v-(10-base) for v in s if not base <= v < base+10}
        assert len(other) <= 1
        live = FULL ^ sum(1 << v for v in local)
        # Contract the other block. Its surviving crossings determine exactly
        # which local vertices can be entered from it or can exit to it.
        enter = sum(1 << i for i in range(1, 5) if 5+i not in other)
        leave = sum(1 << (5+i) for i in range(1, 5) if i not in other)
        jobs.append((j, len(s), live, enter, leave))

    bad, profiles = [0]*len(tests), Counter()
    for out, inc in blocks(swap):
        # Verify the contraction premise for EVERY interior and every 0/1 deletion.
        for deleted in [0] + [1 << i for i in range(10)]:
            live = FULL ^ deleted
            root = live & -live
            assert covers(out, live, root) and covers(inc, live, root)
        f = [0]*4
        for j, size, live, enter, leave in jobs:
            if not (covers(out, live, enter) and covers(inc, live, leave)):
                bad[j] += 1
                f[size] += 1
        profiles[f[2], f[3]] += 1
    return bad, profiles

badA, pA = scan(0)
badB, pB = scan(1)
nA, nB = sum(pA.values()), sum(pB.values())
pairs = nA*nB
print("labelled A interiors, B interiors, pairs:", nA, nB, pairs)

# At most one block loses >=2 vertices. If neither does, both remain strongly
# connected and each four-arc interblock matching has a surviving arc.
fail = [a*nB + b*nA for a, b in zip(badA, badB)]
for r in range(4):
    vals = [v for v, s in zip(fail, tests) if len(s) == r]
    print("deletion size", r, "sets", len(vals),
          "fail every pair", vals.count(pairs),
          "fail some but not all", sum(0 < v < pairs for v in vals),
          "fail no pair", vals.count(0))
print("universal 2-cuts (A=0..9, B=10..19):",
      [s for s, v in zip(tests, fail) if len(s) == 2 and v == pairs])

joint = Counter()
for (a2, a3), na in pA.items():
    for (b2, b3), nb in pB.items():
        joint[a2+b2, a3+b3] += na*nb
assert sum(joint.values()) == pairs
print("strongly 4-connected pairs:", joint[0, 0])
print("per-pair range of failed 2-sets:", min(f for f, g in joint), max(f for f, g in joint))
print("per-pair range of failed 3-sets:", min(g for f, g in joint), max(g for f, g in joint))
```
