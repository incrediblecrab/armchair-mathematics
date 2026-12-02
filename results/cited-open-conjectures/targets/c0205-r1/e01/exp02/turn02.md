```python
from itertools import product, combinations
from collections import Counter

# Exhaust the five-vertex block. A local cut U needs at least three
# distinct outside neighbors, counting its outgoing ports' matched heads.
# Impose the reversed condition for incoming ports as well.
def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def transpose(g):
    h = [0] * len(g)
    for u, row in enumerate(g):
        for v in members(row):
            h[v] |= 1 << u
    return tuple(h)

def good_side(rows, ports):
    union = [0] * (1 << len(rows))
    for U in range(1, len(union)):
        bit = U & -U
        union[U] = union[U ^ bit] | rows[bit.bit_length() - 1]
        if (union[U] & ~U).bit_count() + (U & ports).bit_count() < 3:
            return False
    return True

def pack(g):
    return sum(row << (5*u) for u, row in enumerate(g))

# Independent check on a full 18-vertex completion, directly by deletion.
def embed(g, I):
    rows = list(g) + [0]*13
    for B in (range(5, 11), range(11, 18)):
        for u in B:
            rows[u] = sum(1 << v for v in B if v != u)
    for tails, heads in [(range(3), (6, 8, 10)),
                         ((5, 7, 9), (12, 14, 16)),
                         ((11, 13, 15), tuple(members(I)))]:
        for u, v in zip(tails, heads):
            rows[u] |= 1 << v
    return rows

def reach(g, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        add = g[b.bit_length() - 1] & live & ~seen
        todo |= add
        seen |= add
    return seen

full = (1 << 18) - 1
live_sets = [full ^ sum(1 << v for v in s)
             for k in range(3) for s in combinations(range(18), k)]

def audit_embedding(g, I):
    rows = embed(g, I)
    back = transpose(rows)
    for live in live_sets:
        root = (live & -live).bit_length() - 1
        assert reach(rows, root, live) == reach(back, root, live) == live
    redundant = []
    for u, row in enumerate(g):
        for v in members(row):
            rows[u] ^= 1 << v
            if all(reach(rows, u, live) & (1 << v) for live in live_sets
                   if live & (1 << u) and live & (1 << v)):
                redundant.append((u, v))
            rows[u] ^= 1 << v
    return redundant

T = 0b00111
choices = [tuple(row for row in range(32)
                 if not row & (1 << u) and
                 row.bit_count() + ((T >> u) & 1) >= 3)
           for u in range(5)]
print("row combinations after necessary outdegree filter:",
      len(choices[0])**3 * len(choices[3])**2)
for r in (1, 2, 3):
    I = sum(1 << u for u in (*range(r), *range(3, 3 + (3-r))))
    feasible = set()
    eligible = []
    for g in product(*choices):
        h = transpose(g)
        outdeg = [row.bit_count() + ((T >> u) & 1) for u, row in enumerate(g)]
        indeg = [row.bit_count() + ((I >> u) & 1) for u, row in enumerate(h)]
        if min(indeg) < 3 or not good_side(g, T) or not good_side(h, I):
            continue
        feasible.add(pack(g))
        if all(max(a, b) > 3 for a, b in zip(outdeg, indeg)):
            eligible.append(g)

    hist = Counter()
    best = None
    for g in eligible:
        code = pack(g)
        # Membership tests connectivity alone: a deletion creating (3,3)
        # still counts as redundant if connectivity survives.
        red = [(u, v) for u, row in enumerate(g) for v in members(row)
               if (code ^ (1 << (5*u + v))) in feasible]
        hist[len(red)] += 1
        key = (len(red), sum(row.bit_count() for row in g), g)
        if best is None or key < best[0]:
            best = (key, red)
    (score, arcs, g), red = best
    assert audit_embedding(g, I) == red
    print("port overlap", r, "feasible", len(feasible),
          "no-(3,3)", len(eligible), "redundancy histogram", sorted(hist.items()))
    print("minimum", score, "internal arcs", arcs, "row masks", g,
          "out/in port masks", T, I, "redundant arcs", red,
          "verified in full completion on", len(live_sets), "deletion sets")
```
