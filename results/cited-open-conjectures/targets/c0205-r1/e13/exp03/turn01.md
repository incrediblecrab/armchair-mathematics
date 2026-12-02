```python
from itertools import combinations
from collections import Counter

n = 16
F = (1 << n) - 1
V = range(n)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def interval(s, length):
    return sum(1 << ((s + j) % n) for j in range(length))

def matching(options):
    owner = [-1] * n
    seen = 0

    def augment(i):
        nonlocal seen
        for c in bits(options[i]):
            b = 1 << c
            if seen & b:
                continue
            seen |= b
            if owner[c] < 0 or augment(owner[c]):
                owner[c] = i
                return True
        return False

    for i in sorted(V, key=lambda i: options[i].bit_count()):
        seen = 0
        if not augment(i):
            return None
    m = [-1] * n
    for c, i in enumerate(owner):
        m[i] = c
    return tuple(m)

long_masks = [m for m in range(F + 1) if m.bit_count() == 8]
intervals = [(w - 3, interval(s, w)) for w in range(4, 16) for s in V]
labels, canonical = Counter(), Counter()
removable_hist = Counter()
best = None

def count(stage, multiplicity):
    labels[stage] += multiplicity
    canonical[stage] += 1

for absent in combinations([s for s in V if s not in (0, 7)], 2):
    starts = tuple(s for s in V if s not in absent
                   for _ in range(1 + (s in (0, 7))))
    pair0, pair7 = (sum(1 << i for i in V if starts[i] == s) for s in (0, 7))
    row4 = [interval(s, 4) for s in starts]
    row5 = [interval(s, 5) for s in starts]
    fixed = [sum(1 << i for i in V if row4[i] >> c & 1) for c in V]
    extra = [sum(1 << i for i in V if (starts[i] + 4) % n == c) for c in V]
    base = [m.bit_count() for m in fixed]
    tests = [(bound, I,
              sum(1 << i for i in V if not (row4[i] & ~I)),
              sum(1 << i for i in V if not (row5[i] & ~I)))
             for bound, I in intervals]

    for long in long_masks:
        p, q = long & pair0, long & pair7
        # If exactly one copy is long, keep the first and count both labellings.
        if p == pair0 - (pair0 & -pair0) or q == pair7 - (pair7 & -pair7):
            continue
        weight = (2 if p and p != pair0 else 1) * (2 if q and q != pair7 else 1)
        count("all", weight)
        high = 0
        for c in V:
            d = base[c] + (extra[c] & long).bit_count()
            if d not in (4, 5):
                break
            if d == 5:
                high |= 1 << c
        else:
            assert high.bit_count() == 8
            count("degrees", weight)
            tight = []
            for bound, I, short_in, long_in in tests:
                U = (short_in & ~long) | (long_in & long)
                r = U.bit_count()
                if r > bound:
                    break
                if r == bound:
                    tight.append((I, U))
            else:
                count("expansion", weight)
                rows = [row5[i] if long >> i & 1 else row4[i] for i in V]
                m = matching([rows[i] & (~high if long >> i & 1 else high)
                              for i in V])
                if m is None:
                    continue
                count("matching", weight)
                cover = [fixed[c] | (extra[c] & long) for c in V]
                heavy = {(i, c) for c in bits(high) for i in bits(cover[c] & long)}
                critical = set()
                for I, U in tight:
                    for c in bits(I & high):
                        private = cover[c] & U
                        if private.bit_count() == 1 and private & long:
                            critical.add((private.bit_length() - 1, c))
                assert critical <= heavy
                rem = len(heavy - critical)
                removable_hist[rem] += weight
                if rem == 0:
                    count("minimal", weight)
                key = (rem, -len(critical))
                if best is None or key < best[0]:
                    best = (key, starts, tuple(rows), m, heavy, critical)

assert labels["all"] == 1171170
print("stage: labelled, canonical (only equal-start copy swaps identified)")
for stage in ("all", "degrees", "expansion", "matching", "minimal"):
    print(stage, labels[stage], canonical[stage])
print("removable heavy arcs: labelled-design counts", sorted(removable_hist.items()))

if best is not None:
    _, starts, rows, m, heavy, critical = best
    inv = {c: i for i, c in enumerate(m)}
    D = [sum(1 << inv[c] for c in bits(rows[i]) if c != m[i]) for i in V]
    rev = [sum(1 << i for i in V if D[i] >> j & 1) for j in V]
    assert all(not (D[i] >> i & 1) for i in V)
    degrees = [(D[i].bit_count(), rev[i].bit_count()) for i in V]
    assert sorted(degrees) == [(3, 4)] * 8 + [(4, 3)] * 8

    def reach(G, root, alive):
        seen = todo = 1 << root
        while todo:
            b = todo & -todo
            new = G[b.bit_length() - 1] & alive & ~seen
            todo = (todo ^ b) | new
            seen |= new
        return seen

    deletions = [(S, F ^ sum(1 << v for v in S))
                 for k in range(3) for S in combinations(V, k)]
    for S, alive in deletions:
        root = (alive & -alive).bit_length() - 1
        assert reach(D, root, alive) == reach(rev, root, alive) == alive

    witnesses = {}
    for u in V:
        for v in bits(D[u]):
            H = D.copy()
            H[u] ^= 1 << v
            for S, alive in deletions:
                if u not in S and v not in S and not (reach(H, u, alive) >> v & 1):
                    witnesses[u, v] = S
                    break
    heavy_D = {(i, inv[c]) for i, c in heavy}
    critical_D = {(i, inv[c]) for i, c in critical}
    assert heavy_D == {(u, v) for u in V for v in bits(D[u])
                       if degrees[u][0] > 3 and degrees[v][1] > 3}
    assert heavy_D & witnesses.keys() == critical_D
    assert sum(x.bit_count() for x in D) - len(witnesses) == len(heavy_D - critical_D)
    print("minimum-removable example; starts, lengths, matched columns:")
    print(starts, tuple(r.bit_count() for r in rows), m)
    print("successor masks:", D)
    print("strong deletion sets:", len(deletions))
    print("critical heavy (tail,head): separator",
          {e: witnesses[e] for e in sorted(critical_D)})
    print("removable heavy arcs:", sorted(heavy_D - critical_D))
```
