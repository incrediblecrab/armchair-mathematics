```python
from collections import Counter
from itertools import combinations, product
import numpy as np

n = 31
U = (1 << n) - 1
D0 = (1, 2, 3, 4, 5, 7, 10, 13, 15, 19, 20, 25)
X = (15, 20, 21)

def bits(xs):
    return sum(1 << x for x in xs)

def rot(a, t):
    return ((a << t) & U) | (a >> (n - t))

def subsets(a):
    s = a
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & a

def first_test():
    blocks = [rot(bits(D0), t) for t in range(n)]
    xm = bits(X)
    coords = []
    placements = []
    for e in combinations(X, 2):
        em = bits(e)
        ts = [t for t, b in enumerate(blocks) if b & em == em]
        p = {}
        for t in ts:
            for k in subsets(blocks[t] & ~xm):
                p[k] = p.get(k, 0) | (1 << t)
        coords.append(p)
        placements.append(ts)
    valid = set(coords[0]).intersection(coords[1], coords[2])
    profiles = Counter(tuple(p[k] for p in coords) for k in valid)
    upper = []
    for j in range(3):
        w = Counter()
        for v, count in profiles.items():
            w[v[j]] += count
        # Choose a member whose j-th mask has minimum cardinality.
        upper.append(max(sum(v for b, v in w.items()
                             if b & a and b.bit_count() >= a.bit_count())
                         for a in w))
    common, ts = max(((blocks[a] & blocks[b] & blocks[c] & ~xm).bit_count(),
                      (a, b, c)) for a, b, c in product(*placements))
    print("RESTRICTED: e order", list(combinations(X, 2)),
          "placements", placements, "eligible K", len(valid),
          "distinct profiles", len(profiles), "one-coordinate upper bounds", upper,
          "common-block lower bound", 1 << common, "shifts", ts, flush=True)

def unrestricted(D, demo=False):
    d = bits(D)
    blocks = [rot(d, t) for t in range(n)]
    pointmask = [bits(t for t, b in enumerate(blocks) if b >> x & 1)
                 for x in D]
    masks = [U]
    for p in pointmask:
        masks += [a & p for a in masks]
    star = Counter(masks)
    assert sum(star.values()) == 4096 and all(a & 1 for a in star)
    # Every nonempty placement mask rotates into the zero-star. Rotations
    # preserve multiplicity, not just feasibility.
    W, reps = {}, []
    for a, w in star.items():
        if a not in W:
            reps.append(a)
            for t in range(n):
                b = rot(a, t)
                W[b] = w
        assert W[a] == w
    assert sum(a.bit_count() * w for a, w in W.items()) == 31 * 4096
    m = np.array(list(W), dtype=np.int64)
    w = np.array(list(W.values()), dtype=np.int64)
    sizes = np.array([a.bit_count() for a in W], dtype=np.int8)
    # A singleton placement mask forces a whole family into one star.
    # Otherwise rotate a minimum-cardinality family mask to its representative.
    # Count the FULL weight meeting it; impose no orbit restriction on members.
    upper_by_size = {}
    survivors = []
    for a in reps:
        k = a.bit_count()
        if k == 1:
            continue
        ub = int(w[((m & a) != 0) & (sizes >= k)].sum())
        upper_by_size[k] = max(upper_by_size.get(k, 0), ub)
        if ub >= 4097:
            survivors.append((a, ub))
    if demo:
        sm = np.array(list(star), dtype=np.int64)
        sw = np.array(list(star.values()), dtype=np.int64)
        def trade(T):
            assert all(not a & 1 for a in T)
            assert all(a & b for a, b in combinations(T, 2))
            lost = np.zeros(len(sm), dtype=bool)
            for a in T:
                lost |= (sm & a) == 0
            gain = sum(W[a] for a in T)
            loss = int(sw[lost].sum())
            return len(T), gain, loss, 4096 + gain - loss
        print("START D: size -> anchor upper", sorted(upper_by_size.items()),
              "holes", sum(W.values()), "masks", len(W),
              "private weight per star", star[1], flush=True)
        print("TRADES (outsider masks, gain, union loss, family size):",
              "shift-one star", trade([a for a in W if a & 3 == 2]),
              "majority on shifts 1,2,3",
              trade([a for a in W if not a & 1 and (a & 14).bit_count() >= 2]),
              flush=True)
    return max(upper_by_size.values()), len(survivors), sum(W.values()), len(W)

first_test()
start = unrestricted(D0, True)
cosets = sorted({tuple(sorted(x * h % n for h in (1, 5, 25))) for x in range(1, n)})
classes = Counter()
for four in combinations(cosets, 4):
    D = tuple(sorted(x for c in four for x in c))
    rep = min(tuple(sorted(x * s % n for x in D)) for s in range(1, n))
    classes[rep] += 1
assert sum(classes.values()) == 210
rows = []
for D, mult in sorted(classes.items()):
    ub, survivors, holes, masks = unrestricted(D)
    rows.append((D, mult, ub, survivors, holes, masks))
    print("D", D, "multiplicity", mult, "non-singleton upper", ub,
          "unclosed anchor orbits", survivors, "holes", holes, "masks", masks,
          flush=True)
print("SUMMARY: classes", len(rows), "choices closed",
      sum(mult for _, mult, _, s, _, _ in rows if not s),
      "largest anchor upper", max(r[2] for r in rows),
      "starting-D result", start)
```
