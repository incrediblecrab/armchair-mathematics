```python
from itertools import combinations
from collections import Counter

# Original surviving barrier: L = {x=0, y=1, 2,...,7, p=8, q=9}.
# B = {1,...,7}; p and q have all nine H-neighbors in L.
x, y, p, q = 0, 1, 8, 9
W, B = range(8), range(1, 8)

def mask(vertices):
    return sum(1 << v for v in vertices)

triples = [mask(T) for T in combinations(W, 3)]
sides = (3, 5, 7, 9)
summary = Counter()

for edge in [None, *combinations(B, 2)]:
    N = [0] * 10

    def join(u, v):
        N[u] |= 1 << v
        N[v] |= 1 << u

    join(p, q)
    for v in W:
        join(p, v)
        join(q, v)
    for v in range(2, 8):
        join(x, v)
    if edge is not None:
        join(*edge)

    cap = [9 - n.bit_count() for n in N]
    surplus = sum(cap) - 14 * 3
    assert surplus == 2 - 2 * int(edge is not None)

    # Re-root at pz, where outsider z sees exactly the triple Z in W.
    # For an empty barrier let D be the z-side minus z. All D lie in
    # N(p). Every other vertex on the p-side must see z AND all of D.
    empty = Counter()
    usable_triples = 0
    twin_pairs = set()
    for Z in triples:
        for b in sides:
            for D in combinations([v for v in range(10) if N[p] >> v & 1], b - 1):
                dm = mask(D)
                eligible = Z & ~dm
                for v in D:
                    eligible &= N[v]
                # At least h other outsiders must be on the p-side.
                h = max(0, 11 - b - eligible.bit_count())
                if h and q in D:
                    continue
                if h * max(0, (dm & mask(W)).bit_count() - 3) > surplus:
                    continue
                if any(h + ((Z >> v) & 1) > cap[v] for v in D):
                    continue
                empty[b] += 1

        # A nonempty re-rooted witness requires two saturated singleton
        # vertices with identical closed neighborhoods. Restricting those
        # neighborhoods to the original L is already a necessary test.
        pairs = {(u, v) for u, v in combinations(W, 2)
                 if Z >> u & 1 and Z >> v & 1
                 and (N[u] | (1 << u)) == (N[v] | (1 << v))}
        usable_triples += bool(pairs)
        twin_pairs.update(pairs)

    # Each required twin pair can serve at most this many distinct z's,
    # even without reserving any slots for non-light outsiders.
    light_ceiling = sum(min(cap[u], cap[v]) for u, v in twin_pairs)
    light_floor = 14 - surplus
    kind = "no B-edge" if edge is None else (
        "B-edge incident to y" if y in edge else "ordinary B-edge")
    summary[(kind, tuple(empty[b] for b in sides), usable_triples,
             len(twin_pairs), light_floor, light_ceiling)] += 1

print("kind | empty placements at z-side sizes 3,5,7,9 | usable triples/56"
      " | distinct twin pairs | light outsiders required, supportable | multiplicity")
for row, count in sorted(summary.items()):
    print(*row, count, sep=" | ")
assert sum(summary.values()) == 22
assert all(not any(row[1]) and row[4] > row[5] for row in summary)
```
