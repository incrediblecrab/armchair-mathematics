```python
from collections import Counter
from functools import cache
from itertools import combinations, product

I = range(7)
E = (0, 3, 5, 6)  # even subsets of the three heights, as bit masks
lines = [frozenset((t, (t+1) % 7, (t+3) % 7)) for t in I]
edges = [((t+1) % 7, (t+3) % 7) for t in I]
assert all(len(a & b) == 1 for a, b in combinations(lines, 2))

def fiber(z, i):
    return (z >> (3*i)) & 7

@cache
def supp(z):
    return frozenset(i for i in I if fiber(z, i))

def rotate(m, h):
    return ((m << h) | (m >> (3-h))) & 7

def even_subsets(block):
    choices = [[e << (3*i) for e in E if e & ~m == 0]
               for i, m in enumerate(block)]
    return {sum(p) for p in product(*choices)}

# H | H' contained in some translate of D implies H ^ H' is contained
# there too. In a common fiber-parity slice this XOR is even at every site.
models = {}
seen = set()
star_slices = Counter()
parity_bits = sum(1 << (3*i) for i in I)
for delta, *heights in product(range(3), repeat=5):
    block = [7, 6, 0, 7 ^ (1 << delta), 0, 0, 0]
    for i, h in zip((2, 4, 5, 6), heights):
        block[i] = 1 << h
    D = sum(m << (3*i) for i, m in enumerate(block))
    assert D.bit_count() == 11 and D not in seen
    seen.add(D)
    W = set()
    for t, h in product(I, range(3)):
        W.update(even_subsets([rotate(block[(i-t) % 7], h) for i in I]))
    assert W == models.setdefault(delta, W)

    counts = Counter()
    z = D
    while True:
        counts[(z ^ (z >> 1) ^ (z >> 2)) & parity_bits] += 1
        if not z:
            break
        z = (z-1) & D
    assert len(counts) == 128 and set(counts.values()) == {16}
    star_slices.update(counts.values())

label = {0: 0, 6: 1, 5: 2, 3: 3}  # missing heights 0,1,2 -> 1,w,w^2
def omega(v, power):
    for _ in range(power % 3):
        v = (0, 2, 3, 1)[v]
    return v

for delta, W in sorted(models.items()):
    hist = Counter(len(supp(z)) for z in W)
    assert all(any(supp(z) <= L for L in lines) for z in W)
    common3 = Counter()
    for t, L in enumerate(lines):
        words = even_subsets([7 if i in L else 0 for i in I])
        i, j = edges[t]
        color = {z: (label[fiber(z, t)],
                     label[fiber(z, i)] ^ omega(label[fiber(z, j)], 1-delta))
                 for z in words}
        assert len(words) == 64 and len(set(color.values())) == 16
        assert all(color[u] != color[v] for u, v in combinations(words, 2)
                   if (u ^ v) in W)
        for w in W:
            if supp(w) == L:
                pool = {u for u in W if (u ^ w) in W}
                assert pool <= words
                common3[len(pool)] += 1

    small = {z for z in W if len(supp(z)) <= 2}
    one = {z for z in small if len(supp(z)) <= 1}
    diameter1 = max(sum((u ^ w) in one for u in one) for w in one if w)
    max_core = max_mixed = 0
    for w in small:
        if len(supp(w)) != 2:
            continue
        i, j = sorted(supp(w))
        mask = (7 << (3*i)) | (7 << (3*j))
        a, b = w & (7 << (3*i)), w & (7 << (3*j))
        pool = {u for u in small if (u ^ w) in small}
        core = {u for u in pool if not (u & ~mask)}
        max_core = max(max_core, len(core))
        ext = {a: [], b: []}
        for u in pool - core:
            mid = u & mask
            assert mid in ext and len(supp(u ^ mid)) == 1
            ext[mid].append(u)
            # If only this external pattern is used, every compatible
            # core word is also in the radius-one ball about its midpoint.
            assert all(len(supp(z ^ mid)) <= 1 for z in core if (z ^ u) in small)
        for u, v in product(ext[a], ext[b]):
            if (u ^ v) in small:
                assert (u & ~mask) == (v & ~mask)
                both = {z for z in pool if (z ^ u) in small and (z ^ v) in small}
                assert both == {0, w, u, v}
                max_mixed = max(max_mixed, len(both))

    for i, j in edges:
        allowed = {(x, y) for x, y in product(E[1:], repeat=2)
                   if ((x << (3*i)) ^ (y << (3*j))) in W}
        assert len(allowed) == len({x for x, y in allowed}) == len({y for x, y in allowed}) == 3
    ball_bound = 1 + max(sum(m) for m in product(range(4), repeat=7)
                         if all(not m[i]*m[j] or m[i] == m[j] == 1 for i, j in edges))
    ball_witness = {0} | {e << (3*i) for e in E[1:] for i in (0, 1, 4)}
    assert len(ball_witness) == ball_bound
    assert all((u ^ v) in W for u, v in combinations(ball_witness, 2))
    bound = max(16, diameter1, max_core, max_mixed, ball_bound)
    assert bound == 16
    print("double-height offset", delta, "difference counts by distance", sorted(hist.items()),
          "distance-3 common-pool size:count", sorted(common3.items()),
          "bounds (line, diameter1, core, mixed, ball)",
          (16, diameter1, max_core, max_mixed, ball_bound))

assert len(seen) == 243
print("normalized blocks:", len(seen), "star slice size:count:", dict(star_slices))
print("each block: upper =", 128*16, "attained =", 2**11, "density = 1/1024")
```
