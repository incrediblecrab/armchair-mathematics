```python
from collections import Counter
from itertools import combinations, permutations

# Vertices 0..14 are the lexicographically ordered duads; 15 is infinity.
D = list(combinations(range(1, 7), 2))
E = list(combinations(range(16), 2))
di = {d: i for i, d in enumerate(D)}
ei = {e: i for i, e in enumerate(E)}

def pair(a, b):
    return (a, b) if a < b else (b, a)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(indices):
    return sum(1 << i for i in indices)

G = []
for p in permutations(range(1, 7)):
    if sum(a > b for a, b in combinations(p, 2)) % 2:
        continue
    v = [di[pair(p[a-1], p[b-1])] for a, b in D] + [15]
    G.append((p, tuple(ei[pair(v[a], v[b])] for a, b in E)))
assert len(G) == 360

def search(da, db, expected):
    a, b = di[da], di[db]
    index = ei[pair(a, b)]
    H = [t for _, t in G if t[index] == index]
    reps = {}
    for p, t in G:
        reps.setdefault(t[index], (p, t))
    reps = [reps[j] for j in sorted(reps)]
    assert len(reps) == expected and len(H) * expected == 360

    prescribed = mask([ei[a, 15], ei[b, 15]])
    need = [2 - int(v in (a, b)) for v in range(15)]
    unseen = {i for i, (_, y) in enumerate(E) if y != 15}
    options, sizes = [], []
    while unseen:
        j = min(unseen)
        orb = {t[j] for t in H}
        assert orb <= unseen
        unseen -= orb
        sizes.append(len(orb))
        degree = Counter(v for e in orb for v in E[e])
        if all(d <= need[v] for v, d in degree.items()):
            options.append((mask(orb), tuple(degree.items())))
    options.sort(key=lambda o: -o[0].bit_count())
    n = len(options)
    tail = [[0] * 15 for _ in range(n + 1)]
    for i in reversed(range(n)):
        tail[i] = tail[i + 1].copy()
        for v, d in options[i][1]:
            tail[i][v] += d

    def factors(i, m):
        if not any(need):
            yield m
            return
        if i == n or any(d > cap for d, cap in zip(need, tail[i])):
            return
        om, inc = options[i]
        yield from factors(i + 1, m)
        if all(need[v] >= d for v, d in inc):
            for v, d in inc:
                need[v] -= d
            yield from factors(i + 1, m | om)
            for v, d in inc:
                need[v] += d

    failures, good = Counter(), []
    for m in factors(0, prescribed):
        edges = tuple(bits(m))
        assert len(edges) == 16
        developed = tuple(mask(t[e] for e in edges) for _, t in reps)
        assert len(set(developed)) == expected and m in developed
        # By transitivity it suffices to compare the base to its images.
        bad = mask(j for j, f in enumerate(developed)
                   if f != m and (m & f).bit_count() != 2)
        failures[bad] += 1
        if not bad:
            good.append((m, developed))

    hist = Counter()
    for bad, count in failures.items():
        hist[bad.bit_count()] += count
    print("index", (da, db), "|H|", len(H),
          "finite edge-orbit sizes", sorted(Counter(sizes).items()),
          "base factors", sum(hist.values()), "usable orbits", len(good))
    print("number of bad images : number of base factors", sorted(hist.items()))

    # Small reproducible rejection certificate: each permutation rejects
    # the indicated number of not-yet-rejected factors.
    remaining = {b: c for b, c in failures.items() if b}
    cover = []
    while remaining:
        scores = [sum(c for b, c in remaining.items() if b >> j & 1)
                  for j in range(expected)]
        j = scores.index(max(scores))
        cover.append(("".join(map(str, reps[j][0])), scores[j]))
        remaining = {b: c for b, c in remaining.items() if not (b >> j & 1)}
    print("rejecting permutations (one-line notation), newly rejected:", cover)
    return good

def signing(rows):
    import numpy as np
    B = np.array([[(m >> c) & 1 for c in range(121)] for m in rows],
                 dtype=np.int32)
    I = np.eye(121, dtype=np.int32)
    assert B.shape == (121, 121) and np.array_equal(B @ B.T, 14 * I + 2)
    assert np.all(B.sum(axis=0) == 16)

    # Bit 0 is the RHS. Every flag has its own variable, without symmetry.
    flags, nextbit = [], 1
    for m in rows:
        f = {}
        for c in bits(m):
            f[c] = 1 << nextbit
            nextbit += 1
        flags.append(f)
    pivots = {}
    for i, j in combinations(range(121), 2):
        eq = 1
        for c in bits(rows[i] & rows[j]):
            eq |= flags[i][c] | flags[j][c]
        while eq > 1:
            h = eq.bit_length() - 1
            if h not in pivots:
                pivots[h] = eq
                break
            eq ^= pivots[h]
        if eq == 1:
            return None
    sol = 0
    for h, eq in sorted(pivots.items()):
        if ((eq & sol).bit_count() + (eq & 1)) % 2:
            sol |= 1 << h
    W = B.copy()
    negatives = []
    for i, f in enumerate(flags):
        neg = [c for c, bit in f.items() if sol & bit]
        W[i, neg] = -1
        negatives.append(mask(neg))
    assert np.array_equal(abs(W), B) and np.array_equal(W @ W.T, 16 * I)
    return negatives

left = search((1, 2), (1, 3), 60)
right = search((1, 2), (3, 4), 45)
stars = [(1 << 120) | mask(i for i, e in enumerate(E) if v in e)
         for v in range(16)]
supports = signable = 0
for m, orbit1 in left:
    for n, orbit2 in right:
        if any((m & f).bit_count() != 2 for f in orbit2):
            continue
        supports += 1
        rows = stars + list(orbit1) + list(orbit2)
        neg = signing(rows)
        if neg is not None:
            signable += 1
            if signable == 1:
                print("CERTIFICATE s=15. Column 120 is the common base point.")
                print("Rows as (support mask, negative mask), hexadecimal:",
                      [(hex(r), hex(z)) for r, z in zip(rows, neg)])
print("compatible orbit pairs / complete supports:", supports,
      "supports with an unrestricted signing:", signable)
```
