```python
from itertools import combinations, permutations
from collections import Counter
from math import comb

V = range(1, 16)
ALL = (1 << 30) - 1
def mask(vertices):
    return sum(1 << v for v in vertices)

lines = sorted({tuple(sorted((p, q, p ^ q))) for p, q in combinations(V, 2)})
line_id = {L: i for i, L in enumerate(lines)}
lm = [mask(p - 1 for p in L) for L in lines]

def covers(left):
    if not left:
        yield ()
        return
    first = left & -left
    for i, m in enumerate(lm):
        if m & first and m & left == m:
            for tail in covers(left ^ m):
                yield tuple(sorted((i,) + tail))

spreads = sorted(covers((1 << 15) - 1))
sid = {s: i for i, s in enumerate(spreads)}
base = spreads[0]
choices = [i for i, s in enumerate(spreads) if set(s).isdisjoint(base)]
planes = [tuple(p for p in V if (a & p).bit_count() % 2 == 0) for a in V]
plane_id = {P: j + 15 for j, P in enumerate(planes)}

# Enumerate GL(4,2), retaining the action of the base-spread stabilizer.
stab, base_images = [], set()
for basis in permutations(V, 4):
    f = [0]
    for b in basis:
        f += [x ^ b for x in f]
    if len(set(f)) != 16:
        continue
    def image_line(i):
        return line_id[tuple(sorted(f[p] for p in lines[i]))]
    image = tuple(sorted(image_line(i) for i in base))
    base_images.add(image)
    if image == base:
        li = [image_line(i) for i in range(len(lines))]
        sp = {j: sid[tuple(sorted(li[i] for i in spreads[j]))] for j in choices}
        vp = tuple(f[p] - 1 for p in V) + tuple(
            plane_id[tuple(sorted(f[p] for p in P))] for P in planes)
        stab.append((sp, vp))

assert base_images == set(spreads)
pairs = {(i, j) for i in choices for j in choices}
reps = []
while pairs:
    i, j = min(pairs)
    orbit = {(sp[i], sp[j]) for sp, _ in stab}
    assert orbit <= pairs
    pairs -= orbit
    reps.append((i, j, len(orbit)))

def graph(i, j):
    h = [0] * 30
    def join(x, y):
        h[x] |= 1 << y
        h[y] |= 1 << x
    for a, P in enumerate(planes, 15):
        for p in P:
            join(p - 1, a)
    for l in set(base) | set(spreads[i]):
        for p, q in combinations(lines[l], 2):
            join(p - 1, q - 1)
    for l in set(base) | set(spreads[j]):
        through = [a for a, P in enumerate(planes, 15) if set(lines[l]) <= set(P)]
        assert len(through) == 3
        for a, b in combinations(through, 2):
            join(a, b)
    assert {m.bit_count() for m in h} == {11}
    return h

def subsets(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

def probe(h, x, y):
    # Other odd shores lie in C. Partition every subset of C into
    # nonempty odd blocks with all cross-block pairs present in H.
    C = h[x] & h[y]
    assert C.bit_count() == 4
    def common(m):
        n = ALL
        while m:
            b = m & -m
            n &= h[b.bit_length() - 1]
            m ^= b
        return n
    def partitions(m):
        if not m:
            yield 0
            return
        b = m & -m
        for s in subsets(m ^ b):
            block = b | s
            rest = m ^ block
            if block.bit_count() % 2 and rest & ~common(block) == 0:
                for t in partitions(rest):
                    yield t + 1

    hits = Counter()
    best = {}
    for D in subsets(C):
        multiplicities = Counter(partitions(D))
        if not multiplicities:
            continue
        n = common(D)
        # A and B below omit their endpoints. Both must have even size.
        # Enumerate A explicitly; all admissible B are subsets of one mask.
        for A in subsets(h[y] & n):
            a = A.bit_count()
            if a % 2:
                continue
            bmax = (h[x] & n & common(A)).bit_count()
            for t, mult in multiplicities.items():
                used = t + D.bit_count() + 2 + a
                best[t] = max(best.get(t, 0), used + bmax - bmax % 2)
                need = 14 - used
                if 0 <= need <= bmax and need % 2 == 0:
                    hits[t] += mult * comb(bmax, need)
    return hits, best

print("lines, spreads, disjoint choices, stabilizer, ordered pairs, pair orbits:",
      len(lines), len(spreads), len(choices), len(stab), len(choices)**2, len(reps))
print("L0:", [lines[l] for l in base])
checked = 0
survivors = []
capacity = {}
for i, j, pair_size in reps:
    h = graph(i, j)
    autos = [vp for sp, vp in stab if (sp[i], sp[j]) == (i, j)]
    mixed = {(x, y) for x in range(15) for y in range(15, 30) if not h[x] >> y & 1}
    assert len(mixed) == 120
    edge_orbits = compatible = templates = 0
    while mixed:
        x, y = min(mixed)
        orb = {(f[x], f[y]) for f in autos}
        assert orb <= mixed
        mixed -= orb
        hits, best = probe(h, x, y)
        weight = len(orb) * pair_size
        checked += weight
        edge_orbits += 1
        templates += len(orb) * sum(hits.values())
        compatible += len(orb) * bool(hits)
        for t, value in best.items():
            capacity.setdefault(t, Counter())[value] += weight
    print("L1,L2 ids; pair orbit size; mixed edge orbits; compatible edges/120; templates:",
          i, j, pair_size, edge_orbits, compatible, templates)
    if compatible == 120:
        survivors.append((i, j))
assert checked == len(choices)**2 * 120
print("weighted mixed edges checked:", checked)
print("maximum attainable residual order by barrier size (order: weighted frequency):",
      {t: dict(sorted(c.items())) for t, c in sorted(capacity.items())})
print("pair representatives surviving the mixed-edge test:", survivors)
```
