```python
import itertools
from collections import Counter
from math import comb
import numpy as np

P = list(itertools.permutations(range(4)))
idx = {p: i for i, p in enumerate(P)}
mul = np.array([[idx[tuple(p[q[i]] for i in range(4))] for q in P] for p in P],
               dtype=np.uint8)
inv = [int(np.flatnonzero(mul[g] == 0)[0]) for g in range(24)]
cl = np.array([min(g, inv[g]) for g in range(24)], dtype=np.uint8)
bits = np.left_shift(np.int32(1), np.arange(24, dtype=np.int32))
FULL = (1 << 24) - 1

units = [(1 << g) | (1 << inv[g]) for g in range(1, 24) if g <= inv[g]]
ds = [0]
for u in units:
    ds += [d | u for d in ds]
ds = sorted(d for d in ds if d.bit_count() == 9)
assert len(ds) == 6154
conj = [[int(mul[mul[h, g], inv[h]]) for g in range(24)] for h in range(24)]
covered, graphs = set(), []
for d in ds:
    if d in covered:
        continue
    members = [g for g in range(1, 24) if d >> g & 1]
    orbit = {sum(1 << c[g] for g in members) for c in conj}
    assert d == min(orbit) and covered.isdisjoint(orbit)
    graphs.append((d, len(orbit)))
    covered.update(orbit)
assert covered == set(ds)
print("D masks and conjugacy representatives:", len(ds), len(graphs), flush=True)

lookup = np.zeros((24, 3, 256), dtype=np.int32)
for b in range(1, 256):
    t = (b & -b).bit_length() - 1
    for j in range(3):
        lookup[:, j, b] = lookup[:, j, b & (b-1)] | bits[mul[:, 8*j+t]]

def translate(g, a):
    L = lookup[g]
    return L[0, a & 255] | L[1, (a >> 8) & 255] | L[2, a >> 16]

order = []
for g in range(24):
    b, t = g, 1
    while b:
        b, t = int(mul[b, g]), t + 1
    order.append(t)

pop = np.array([0], dtype=np.uint8)
for _ in range(23):
    pop = np.concatenate((pop, pop + 1))
oid = np.full(1 << 24, -1, dtype=np.int32)
back = np.empty(1 << 24, dtype=np.uint8)
oid[0] = back[0] = 0
reps, transitions = [np.array([0], dtype=np.int32)], [{}]
for r in range(2, 13, 2):
    a = 2 * np.flatnonzero(pop == r-1).astype(np.int32) + 1
    # Keep the least translate among translates containing the identity.
    for g in range(1, 24):
        b = translate(g, a)
        a = a[((b & 1) == 0) | (a <= b)]
    assert 24*len(a) == sum(comb(24//t, r//t) for t in order if r % t == 0)
    ids = np.arange(len(a), dtype=np.int32)
    for g in reversed(range(24)):
        b = translate(g, a)
        oid[b], back[b] = ids, g
    layer = {}
    for y in range(1, 24):
        rows = np.flatnonzero(a & bits[y])
        child = oid[a[rows] ^ 1 ^ bits[y]]
        assert (child >= 0).all()
        layer[y] = rows, child
    reps.append(a)
    transitions.append(layer)
del pop
assert np.count_nonzero(oid >= 0) == sum(comb(24, r) for r in range(0, 13, 2))
comp = oid[FULL ^ reps[6]]
assert np.array_equal(comp[comp], np.arange(len(comp)))
print("Translation orbits for sizes 0,2,...,12:", list(map(len, reps)), flush=True)

def evaluate(d):
    allowed = [y for y in range(1, 24) if not (d >> y & 1)]
    classes = {int(cl[y]) for y in allowed}
    assert len(allowed) == 14
    # Counts are at most 11!! = 10395. Save one successful partner per state.
    p, partner = [np.array([1], dtype=np.uint16)], [None]
    for j in range(1, 7):
        a = np.zeros(len(reps[j]), dtype=np.uint16)
        choice = np.zeros(len(a), dtype=np.uint8)
        for y in allowed:
            rows, child = transitions[j][y]
            v = p[-1][child]
            a[rows] += v
            if v.all():
                choice[rows] = y
            else:
                choice[rows[v != 0]] = y
        p.append(a)
        partner.append(choice)
    matched = p[6] != 0
    assert matched.any()
    mismatch = int(np.count_nonzero(matched != matched[comp]))
    if mismatch:
        return mismatch, None

    # A forced edge requires a positive half-count attained by a 10-set.
    possible = np.zeros(10396, dtype=bool)
    possible[p[5]] = True
    possible[0] = False
    rows = np.flatnonzero(possible[p[6]])
    S = reps[6][rows]
    remaining = S.copy()
    target = p[6][rows]
    witnesses = {}
    for j in range(6, 0, -1):
        h = back[remaining]
        y = partner[j][oid[remaining]]
        assert (y != 0).all()
        z = mul[h, y]
        edge = bits[h] | bits[z]
        assert np.all((remaining & edge) == edge)
        # remaining = h * representative; the chosen edge is {h,h*y}.
        through = p[5][oid[S ^ edge]]
        hits = np.flatnonzero(through == target)
        for c, first in zip(*np.unique(cl[y[hits]], return_index=True)):
            c = int(c)
            if c not in witnesses:
                i = hits[first]
                witnesses[c] = (int(h[i]), int(z[i]), f"{int(S[i]):06x}",
                                int(target[i]), int(through[i]), int(p[6][comp[rows[i]]]))
        remaining ^= edge
    assert not remaining.any()
    return 0, (sorted(classes - witnesses.keys()), witnesses, int((~matched).sum()))

codes = []
hist_reps, hist_masks = Counter(), Counter()
outcomes_reps, outcomes_masks = Counter(), Counter()
best = None
for i, (d, weight) in enumerate(graphs):
    mismatch, result = evaluate(d)
    if mismatch:
        codes.append("-")
        outcome = "closure fails"
    else:
        missing, witnesses, bad_halves = result
        m = len(missing)
        codes.append("0123456789ABCDEFG"[m])
        key = (len(witnesses) + m, m)
        hist_reps[key] += 1
        hist_masks[key] += weight
        outcome = "closure passes, some unmatched halves" if bad_halves else "all halves matched"
        record = (m, f"{d:06x}", missing, bad_halves, witnesses)
        if best is None or m < best[0]:
            best = record
        if m == 0:
            print("COUNTEREXAMPLE (missing count, D hex, missing classes, unmatched half-orbits,"
                  " witnesses[class]=(u,v,S hex,p(S),p(S-uv),p(V-S))):", record, flush=True)
    outcomes_reps[outcome] += 1
    outcomes_masks[outcome] += weight
    if (i+1) % 80 == 0:
        print("Completed", i+1, "of", len(graphs), flush=True)

print("Outcomes (representatives):", dict(outcomes_reps))
print("Outcomes (all D):", dict(outcomes_masks))
print("(total edge-difference classes, missing classes): representatives, all D")
for key in sorted(hist_reps):
    print(key, hist_reps[key], hist_masks[key])
print("Per representative, sorted by least conjugate D bitmask; '-' fails closure,"
      " otherwise hexadecimal number of missing classes:")
print("".join(codes))
print("Best (missing count, D hex, missing classes, unmatched half-orbits, witnesses):", best)
```
