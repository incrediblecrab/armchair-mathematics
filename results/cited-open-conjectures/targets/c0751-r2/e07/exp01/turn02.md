```python
from itertools import combinations, permutations, product, chain
from collections import Counter
from functools import cache, reduce
from operator import or_

def edges(n):
    return {ij: 1 << k for k, ij in enumerate(combinations(range(n), 2))}

def types(n, E):
    triples = [E[a,b] | E[a,c] | E[b,c] for a,b,c in combinations(range(n), 3)]
    doubles = [E[a,b] | E[c,d] for (a,b),(c,d) in combinations(E, 2)
               if len({a,b,c,d}) == 4]
    return triples, doubles

def covers(mask, choices):
    if not mask:
        yield ()
        return
    first = mask & -mask
    for c in choices:
        if c & first and (c & mask) == c:
            for tail in covers(mask ^ c, choices):
                yield (c,) + tail

Q, E = edges(6), edges(8)
qt, qd = types(6, Q)
_, sd = types(8, E)
fiber = (0,0,1,1,2,3,4,5)
anchor = E[0,1] | E[2,3]
lift = {b: 0 for b in Q.values()}
for (i,j), b in E.items():
    a,c = sorted((fiber[i],fiber[j]))
    if a != c:
        lift[Q[a,c]] |= b

extensions = {}
for q in qt + qd:
    m = sum(v for b,v in lift.items() if q & b)
    extensions[q] = list(covers(m, [d for d in sd if (d & m) == d]))

# Relabelings fixing the distinguished direction, including interchange
# of its two nonsingleton fibers.
relabels = []
for a,b in permutations(((0,1),(2,3))):
    for aa,bb,tail in product(permutations(a), permutations(b), permutations(range(4,8))):
        s = aa + bb + tail
        move = {v: E[tuple(sorted((s[i],s[j])))] for (i,j),v in E.items()}
        relabels.append({d: move[d & -d] | move[d ^ (d & -d)] for d in sd})
assert len(relabels) == 192

orbits = Counter()
for pencil in covers(sum(Q.values()), qt + qd):
    for groups in product(*(extensions[q] for q in pencil)):
        key = min(tuple(sorted(tuple(sorted(t[d] for d in g)) for g in groups))
                  for t in relabels)
        orbits[key] += 1
assert sum(orbits.values()) == 128
print("Anchored covers: orbit size -> number of orbits:", sorted(Counter(orbits.values()).items()))

def plane_masks(s=(0,)):
    k = max(s) + 1
    if len(s) == 8:
        if k == 4:
            yield sum(b for (i,j),b in E.items() if s[i] == s[j])
        return
    for t in range(min(k + 1, 4)):
        yield from plane_masks(s + (t,))

planes = list(plane_masks())
assert len(set(planes)) == len(planes) == 1701
F = edges(14)
all_pairs = sum(F.values())
miss_hist = Counter()
surviving_covers = complete_diagrams = 0

for groups, weight in orbits.items():
    D = (anchor,) + tuple(sorted(chain.from_iterable(groups)))
    assert len(D) == len(set(D)) == 14 and sum(D) == sum(E.values())
    prescribed = {anchor | sum(g) for g in groups}
    rows = {}
    for p in planes:
        if any((p & d) not in (0,d) for d in D):
            continue
        inside = [i for i,d in enumerate(D) if p & d]
        if len(inside) >= 2:
            rows[p] = sum(F[i,j] for i,j in combinations(inside, 2))
    assert prescribed <= rows.keys()
    used = 0
    for p in prescribed:
        assert not (used & rows[p])
        used |= rows[p]
    remaining = all_pairs ^ used
    available = [r for r in rows.values() if not (r & used)]
    missing = (remaining & ~reduce(or_, available, 0)).bit_count()
    count = 0 if missing else sum(1 for _ in covers(remaining, available))
    miss_hist[missing] += weight
    surviving_covers += weight * bool(count)
    complete_diagrams += weight * count

print("Uncovered direction-pairs after fixing pencil -> labeled anchored covers:",
      sorted(miss_hist.items()))
print("Surviving anchored covers, complete anchored diagrams:", surviving_covers, complete_diagrams)

# Independent real-realizability obstruction: sweep the six projected
# fibers through a half-turn. At each critical angle exactly two blocks
# are lost, so reverse an increasing triple or two disjoint increasing pairs.
moves = [((i,i+3),) for i in range(4)]
moves += [((i,i+2),(j,j+2)) for i,j in combinations(range(5), 2) if i+2 <= j]
orders = Counter()
@cache
def sweep(s):
    inv = sum(a > b for a,b in combinations(s, 2))
    orders[inv] += 1
    if inv == 15:
        return 1
    total = 0
    for move in moves:
        if all(all(s[k] < s[k+1] for k in range(i,j-1)) for i,j in move):
            t = list(s)
            for i,j in move:
                t[i:j] = reversed(t[i:j])
            total += sweep(tuple(t))
    return total

print("Six-fiber allowable half-turn paths to reverse:", sweep(tuple(range(6))))
print("Reachable orders by inversion count:", sorted(orders.items()))
```
