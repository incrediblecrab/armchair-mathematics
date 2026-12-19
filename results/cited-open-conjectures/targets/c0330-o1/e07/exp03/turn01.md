```python
from functools import cache
from math import comb
import numpy as np

@cache
def templates(k):
    chords = [(i, j) for i in range(k) for j in range(i + 2, k)]
    L = len(chords)
    masks = np.arange(1 << L, dtype=np.uint16)
    pop = np.fromiter((i.bit_count() for i in range(1 << L)), dtype=np.int16)
    degree = []
    for i in range(k):
        incident = sum(1 << h for h, edge in enumerate(chords) if i in edge)
        degree.append(pop[masks & incident])
    placements = []
    for S in range(1 << k):
        Xpos = tuple(i for i in range(k) if S >> i & 1)
        TT = sum(1 << h for h, (i, j) in enumerate(chords)
                 if not (S & ((1 << i) | (1 << j))))
        b = pop[masks & TT]
        placements.append((Xpos, b, b * (L + 1) + pop))
    return chords, pop, degree, placements

@cache
def screen(k, d, p):
    chords, a, degree, placements = templates(k)
    L = len(chords)
    cap = [np.minimum(p, d - deg) for deg in degree]
    best_g = np.full((L + 1, L + 1), -1, dtype=np.int16)  # indexed by (b,a)
    best = full_only = -1
    witness = None
    tested = 0
    for Xpos, b, ba in placements:
        if len(Xpos) > p:
            continue
        tested += len(a)
        g = np.full_like(a, (p - len(Xpos)) * min(p, d))
        for i in Xpos:
            g += cap[i]
        np.maximum.at(best_g.ravel(), ba, g)
        score = 2 * a - b + g
        h = int(np.argmax(score))
        if int(score[h]) > best:
            best = int(score[h])
            witness = (tuple(i + 1 for i in Xpos),
                       tuple((i + 1, j + 1) for t, (i, j) in enumerate(chords)
                             if h >> t & 1),
                       (int(a[h]), int(b[h]), int(g[h])))
        full_only = max(full_only, int(score[-1]))

    frontiers = []
    paired = -1
    for b0, row in enumerate(best_g):
        frontier = []
        high = -1
        for a0 in range(L, -1, -1):
            g0 = int(row[a0])
            if g0 > high:
                frontier.append((a0, g0))
                high = g0
        frontiers.append(tuple(frontier))
        for ax, gx in frontier:
            for ay, gy in frontier:
                paired = max(paired, ax + ay - b0 + min(gx, gy))
    # A pair is bounded by the average of its two diagonal scores;
    # pairing a maximizing record with itself attains the relaxed maximum.
    assert paired == best
    return paired, full_only, witness, tested, tuple(frontiers)

for p in (9, 10):
    v, full, witness, tested, frontiers = screen(7, 11, p)
    print("PRIMARY", dict(p=p, Dmax=(10-p)*11+2+v, D0=121,
          templates=tested, nondominated=sum(map(len, frontiers)),
          X_path_positions=witness[0], selected_chords=witness[1],
          record_a_b_g=witness[2]), flush=True)

# (k,m,d,r,P) from the finite-closure table; None means no large range.
rows = [
    (5,10,6,0,None), (5,11,7,1,6), (5,12,8,2,6), (5,13,8,1,8),
    (6,13,8,0,None), (6,14,9,1,None), (6,15,9,0,9), (6,15,10,2,9),
    (6,16,11,3,8), (6,17,10,0,10), (6,17,11,2,10),
    (7,14,9,0,None), (7,15,10,1,None), (7,16,11,2,None), (7,17,11,1,None),
    (6,14,10,3,7),  # separate t=3 regression mentioned in the log
]
unexpected = []
full_differences = []
for k, m, d, r, P in rows:
    o = m - k
    c = m // {5:6, 6:10, 7:14}[k]
    D0 = comb(m-1, 2) + c
    Dexact = comb(m-1, 2) + ((m+4)//6 if k == 5 else c)
    bounds = []
    for p in range(1, o+1):
        v, full, *_ = screen(k, d, p)
        bounds.append((o-p)*d + 2 + v)
        if v != full:
            full_differences.append((k,m,d,p,v,full))
    survive = [p for p, bound in enumerate(bounds, 1) if bound >= D0]
    extra = [p for p in survive if p > r and (P is None or p < P)]
    unexpected.extend((k,m,d,p) for p in extra)
    print((k,m,d), "D0", D0, "bounds[p=1..o]", bounds,
          "survive", survive, "unlisted", extra,
          "exact_violation_threshold", Dexact, flush=True)
print("All unlisted threshold hits:", unexpected)
print("Cases where omitting chords improved the relaxed maximum:", full_differences)
```
