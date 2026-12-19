```python
from collections import Counter, defaultdict
from itertools import combinations

def mask(points):
    return sum(1 << x for x in set(points))

def submasks(m):
    s = m
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & m

def prepare(n, D, W, usize):
    full = (1 << n) - 1
    blocks = [((D << t) & full) | (D >> (n - t)) for t in range(n)]
    A = set()
    for b in blocks:
        A.update(submasks(b))
    fibers = defaultdict(list)
    for x in A:
        fibers[x & ~W].append(x & W)
    return blocks, [(o, xs) for o, xs in fibers.items() if len(xs) >= usize]

def clique(adj, P, need):
    if need == 0:
        return ()
    if P.bit_count() < need:
        return None
    order, remaining, color = [], P, 0
    while remaining:
        color += 1
        independent = remaining
        while independent:
            bit = independent & -independent
            i = bit.bit_length() - 1
            order.append((i, color))
            remaining ^= bit
            independent &= remaining & ~adj[i]
    for i, bound in reversed(order):
        if bound < need:
            break
        tail = clique(adj, P & adj[i], need - 1)
        if tail is not None:
            return (i,) + tail
        P ^= 1 << i
    return None

stats = defaultdict(Counter)

def screen(n, D, W, groups, prepared, label):
    blocks, fibers = prepared
    usize = 1 << (W.bit_count() - len(groups))
    baseline = (1 << D.bit_count()) // usize
    syndrome = {
        x: sum((g & -g) for g in groups if (x & g).bit_count() % 2)
        for x in submasks(W)
    }
    V = set()
    for outside, xs in fibers:
        counts = Counter(syndrome[x] for x in xs)
        V.update(outside | p for p, count in counts.items() if count == usize)
    star = {(x & ~W) | syndrome[x & W] for x in submasks(D)}
    assert len(star) == baseline and star <= V and 0 in V
    vertices = sorted(V - {0})
    adj = [sum(1 << j for j, y in enumerate(vertices)
               if x != y and (x ^ y) in V) for x in vertices]
    # The zero coset is fixed; a strict improvement needs baseline more vertices.
    hit = clique(adj, (1 << len(vertices)) - 1, baseline)
    stats[n, D.bit_count()][len(V)] += 1
    if label == "orbits of 1,2,3,4":
        print(label, "admissible cosets:", len(V), "strict improvement:", hit is not None)
    if hit is None:
        return

    reps = [0] + [vertices[i] for i in hit]
    U = [x for x, p in syndrome.items() if p == 0]
    holes = {r ^ u for r in reps for u in U}
    size = len(holes)
    assert size == len(reps) * usize > 1 << D.bit_count()
    bits = [1 << i for i in range(n)]
    for bit in bits:
        holes = {x ^ bit if x & bit and (x ^ bit) not in holes else x for x in holes}
    assert len(holes) == size
    assert all((h ^ b) in holes for h in holes for b in bits if h & b)
    maximal = sorted(h for h in holes if not any((h | b) in holes for b in bits if not h & b))
    placements = Counter()
    for i, h in enumerate(maximal):
        for k in maximal[i:]:
            union = h | k
            placements[sum((union & ~block) == 0 for block in blocks)] += 1
    assert 0 not in placements
    print("CERTIFIED HIT", label, "n", n, "D mask", D, "W mask", W,
          "parity masks", groups, "representatives", reps, "compressed size", size,
          "maximal holes", len(maximal), "placement histogram including diagonal", dict(placements),
          flush=True)
    raise SystemExit

# CRT encoding: residue i in Z/42 denotes (i mod 21, i mod 2).
W = mask(i for i in range(42) if i % 21 in (0, 1, 7, 14))
D = W | mask([8, 3])
prepared = prepare(42, D, W, 128)
for J in submasks(W):
    if J:
        screen(42, D, W, [J], prepared, ("J", J))
print("Z/42 complete; admissible-coset count -> number of J:",
      sorted(stats[42, 10].items()), flush=True)

def orbit(a):
    return mask((a, 5*a % 31, 25*a % 31))

orbits = sorted({orbit(a) for a in range(31)})
initial = tuple(sorted(orbit(a) for a in (1, 2, 3, 4)))
choices = [initial] + [gs for gs in combinations(orbits, 4) if gs != initial]
for gs in choices:
    D = sum(gs)
    usize = 1 << (D.bit_count() - 4)
    screen(31, D, D, gs, prepare(31, D, D, usize),
           "orbits of 1,2,3,4" if gs == initial else ("orbit masks", gs))

for key, hist in sorted(stats.items()):
    print("(n, |D|)", key, "cases", sum(hist.values()),
          "admissible-coset count -> frequency", sorted(hist.items()),
          "exact maximum words in each case", 1 << key[1])
```
