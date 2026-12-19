```python
from itertools import combinations, permutations, product
from collections import Counter

# Colors are the ten 2-subsets of [5]. Compute exact-length walk relations.
P = tuple((1 << i) | (1 << j) for i, j in combinations(range(5), 2))
adj = {a: [b for b in P if not (a & b)] for a in P}
def d(a, b):
    return 2 - (a & b).bit_count()

walk = [{(a, a) for a in P}]
for _ in range(9):
    walk.append({(a, c) for a, b in walk[-1] for c in adj[b]})
print("path length -> number of ordered endpoint pairs:",
      {n: len(walk[n]) for n in (1, 3, 5, 7, 9)})
assert walk[3] == {(a, b) for a in P for b in P if a != b}
assert all(len(walk[n]) == 100 for n in (5, 7, 9))

def pair(s):
    return sum(1 << (int(c) - 1) for c in s)

def show(a):
    return ''.join(str(i + 1) for i in range(5) if a & (1 << i))

templates = {k: tuple(map(pair, v.split())) for k, v in {
    (0, 0): "12 12 34 35", (1, 0): "12 13 24 25",
    (0, 1): "12 12 15 34", (1, 1): "35 15 12 34"
}.items()}

# Bit 2*i+j repairs L_i--R_j. Test all four edges, including extra repairs.
state, witness = {}, {}
for m in range(16):
    e = [[(m >> (2*i+j)) & 1 for j in range(2)] for i in range(2)]
    x = int(all(any(e[i][j] for i in range(2)) for j in range(2)))
    y = int(all(any(e[i][j] for j in range(2)) for i in range(2)))
    state[m] = x, y
    w = templates[x, y]
    valid = [L+R for L, R in product(permutations(w[:2]), permutations(w[2:]))
             if d(*L) == x and d(*R) == 1+y and
             all((L[i], R[j]) in walk[1+2*e[i][j]]
                 for i, j in product(range(2), repeat=2))]
    assert valid, ("square", m, x, y)
    witness[m] = valid[0]
print("square state -> number of labeled masks:", sorted(Counter(state.values()).items()))
print("mask (decimal) -> witness in L0,L1,R0,R1 order:",
      {m: '/'.join(map(show, w)) for m, w in witness.items()})

# Verify that a palette permutation can move an ordered anchor/endpoint
# pair to EVERY ordered pair at the same distance.
maps = [{a: sum(1 << p[i] for i in range(5) if a & (1 << i)) for a in P}
        for p in permutations(range(5))]
by_d = [{(a, b) for a, b in product(P, repeat=2) if d(a, b) == h}
        for h in range(3)]
for h, orbit in enumerate(by_d):
    for a, b in orbit:
        assert {(p[a], p[b]) for p in maps} == orbit

# Hold the entire old prefix fixed. Count legal new endpoints after
# matching the new anchor to the old one; take the minimum over old pairs.
choices = {}
for u, v in product((1, 2), (0, 1)):
    choices[u, v] = tuple(
        min(sum(d(anchor, new) == v and (old, new) in walk[n] for new in P)
            for anchor, old in by_d[u])
        for n in (1, 3))
print("(old distance,new distance) -> min choices (intact join,repaired join):",
      choices)

joins = Counter()
for m, s in product(range(16), repeat=2):
    y, x = state[m][1], state[s][0]
    for repaired in (0, 1):
        if not (repaired or y or x):
            continue  # Two intact two-edge routes and the join form a pentagon.
        assert choices[1+y, x][repaired] > 0, ("join", m, s, repaired)
        joins[1+2*repaired] += 1
print("admissible ordered mask pairs passed, by join length:", dict(sorted(joins.items())))

caps = Counter()
for m, w in witness.items():
    for side, endpoints, hit in (("left", w[:2], state[m][0]),
                                 ("right", w[2:], state[m][1])):
        for cap in range(8):
            if not (cap or hit):
                continue  # An intact cap and an intact two-edge route form a pentagon.
            n = 3 + 2*cap.bit_count()
            assert endpoints in walk[n], ("cap", side, m, cap)
            caps[side, n] += 1
print("admissible labeled cap cases passed, by (side,length):", dict(sorted(caps.items())))
print("All local checks passed; each join extends a fixed prefix, regardless of chain length.")
```
