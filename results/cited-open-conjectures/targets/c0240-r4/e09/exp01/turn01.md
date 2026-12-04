```python
from collections import Counter
from itertools import combinations
from random import Random

N = 24
C0 = (1 << 0) | (1 << 8) | (1 << 16)
target = (1, 5, 2)

def points(p):
    a, b, s = p
    return {0, 8, s} | {r + h for r in (a, b) for h in (0, 8, 16)}

def orbit(p):
    a, b, s = p
    out = set()
    for u in (1, 5, 7, 11, 13, 17, 19, 23):
        t = 0 if u % 3 == 1 else 8
        assert {t, (8*u + t) % N} == {0, 8}
        i, j = sorted((u*a % 8, u*b % 8))
        out.add((i, j, (u*s + t) % N))
    return out

def screened(p):
    D = points(p)
    return all(len({x % 4 for x in D if x % 3 == k}) == 3
               and sum(x % 3 == k for x in D) == 3 for k in range(3))

def submasks(m):
    x = m
    while True:
        yield x
        if not x:
            return
        x = (x - 1) & m

def quotient(x):
    return (x & ~C0) | ((x & C0).bit_count() & 1)

def image(x, cols):
    y = 0
    while x:
        bit = x & -x
        y ^= cols[bit.bit_length() - 1]
        x ^= bit
    return y

def try_coloring(good, seed):
    # The high color bit is C0-parity. On even representatives it remains
    # to make every nonempty support have nonzero six-bit column sum.
    even = {x for x in good if not (x & 1)}
    maxima = []
    for x in sorted(even, key=lambda x: (-x.bit_count(), x)):
        if not any((x & m) == x for m in maxima):
            maxima.append(x)
    if any(m.bit_count() > 6 for m in maxima):
        return None, maxima
    inc = {i: [j for j, m in enumerate(maxima) if m >> i & 1]
           for i in range(N) if not (C0 >> i & 1)}
    rng = Random(seed)
    for _ in range(512):
        spans = [{0} for m in maxima]
        cols = [64 if C0 >> i & 1 else 0 for i in range(N)]
        order = sorted((i for i in inc if inc[i]),
                       key=lambda i: (-len(inc[i]), rng.random()))
        for i in order:
            forbidden = set().union(*(spans[j] for j in inc[i]))
            avail = [v for v in range(1, 64) if v not in forbidden]
            if not avail:
                break
            v = cols[i] = rng.choice(avail)
            for j in inc[i]:
                spans[j] |= {w ^ v for w in spans[j]}
        else:
            assert all(image(x, cols) != 0 for x in good if x)
            return cols, maxima
    return None, maxima

placements = {(a, b, s) for a, b in combinations(range(1, 8), 2)
              for s in range(N) if s % 8 not in (0, a, b)}
reps = {min(orbit(p)) for p in placements}
assert sum(len(orbit(p)) for p in reps) == len(placements) == 315
assert all(len({screened(q) for q in orbit(p)}) == 1 for p in reps)
todo = {p for p in reps if not screened(p)}
todo.remove(min(orbit(target)))
todo.add(target)
print("placements / affine classes:", len(placements), len(reps))
print("screened placements / classes:", sum(map(screened, placements)),
      sum(map(screened, reps)))
print("row: (full residues a,b,singleton s), orbit size, |E|, good cosets,"
      " edges, certificate (24 consecutive two-hex-digit columns in point order)")

pending = []
stats = Counter()
for p in [target] + sorted(todo - {target}):
    D = points(p)
    blocks = [sum(1 << ((x+t) % N) for x in D) for t in range(N)]
    E = {x for m in blocks for x in submasks(m)}
    counts = Counter(map(quotient, E))
    good = {q for q, size in counts.items() if size == 4}
    V = (0, 1 | (1 << 8), 1 | (1 << 16), (1 << 8) | (1 << 16))
    assert good == {q for q in counts if all(q ^ v in E for v in V)}
    assert 0 in good

    # A full block containing C0 attains 128 vertices, including zero.
    block = blocks[-p[0] % N]
    assert block & C0 == C0
    lower = {quotient(x) for x in submasks(block)}
    assert len(lower) == 128 and all(x ^ y in good for x in lower for y in lower)

    vertices = sorted(good)
    edges = sum((x ^ y) in good for i, x in enumerate(vertices) for y in vertices[:i])
    cols, maxima = try_coloring(good, 240000 + 1000*p[0] + 30*p[1] + p[2])
    if cols is None:
        pending.append(p)
        cert = "UNRESOLVED"
    else:
        # Distinct adjacent vertices differ by a nonzero good representative.
        # This checks the linear coloring against the enumerated differences.
        assert all(image(q, cols) for q in good - {0})
        assert len({image(q, cols) for q in lower}) == 128
        cert = "".join(f"{c:02x}" for c in cols)
        stats[128] += 1
    print(p, len(orbit(p)), len(E), len(good), edges, cert)
    if p == target:
        print("target maximal even outside supports:",
              [[i for i in range(N) if m >> i & 1] for m in maxima])
print("certified clique optima (value: class count):", dict(stats))
print("pending exact clique search:", pending)
```
