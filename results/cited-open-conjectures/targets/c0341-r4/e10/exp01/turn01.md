```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Paired-mask reduction: spend one unit on the empty mask. The remaining
# capacities are L_e - (L_e mod 2). If every odd core cycle has remaining
# capacity >= 10, Proposition 3 on the parity subdivision gives a rational
# mixture of defect masks of mass 10 within these capacities. Pairing each
# mask with its complement makes every branch marginal exactly 5.
#
# A failing cycle must have length 13 and five odd chains: a simple core
# cycle has at most six edges. If it uses six, every branch lies on this
# C13. Every chord can follow the same-parity arc, whose length is at most
# the chord length by odd girth. If it uses five, only one branch is off
# C13. Its four neighbors cut C13 into three odd gaps and one even gap.
# Test all four-spoke instances; the other chords again follow rim arcs.

def rim_coloring(triple):
    defects = [set(triple)] + [{e} for e in range(13) if e not in triple]
    labels = [0] * 13
    for color, edges in enumerate(defects):
        start = min(edges)
        bit = 0
        for step in range(13):
            v = (start + step) % 13
            labels[v] |= bit << color
            if v in edges:
                assert bit == 0
            else:
                bit ^= 1
        assert bit == 0
    assert all(x.bit_count() == 5 for x in labels)
    assert all(not (labels[i] & labels[(i+1) % 13]) for i in range(13))
    return labels

# On C13 an (11:5)-coloring misses exactly one color on each edge.
# Each color is missed an odd number of times, so one is missed three
# times, at odd cyclic gaps, and all others once. Enumerate up to relabeling.
rims = np.array([
    rim_coloring((a,b,c)) for a,b,c in combinations(range(13), 3)
    if (b-a) % 2 and (c-b) % 2 and (13+a-c) % 2
], dtype=np.int16)
assert len(rims) == 91
hands = np.array([s for s in range(1 << 11) if s.bit_count() == 5],
                 dtype=np.int16)
pop = np.array([s.bit_count() for s in range(1 << 11)], dtype=np.int8)

# C13 -> C11 winds once with exactly one reversed step, up to reflection.
folds = np.array([[(v - 2*int(v > e)) % 11 for v in range(13)]
                  for e in range(13)], dtype=np.int8)

def upward(minima, starts, shape):
    # Grid coordinates advance by 2, preserving each spoke parity.
    idx = np.maximum(0, (minima - starts) // 2)
    assert (idx < np.array(shape)).all()
    ok = np.zeros(shape, dtype=bool)
    ok[tuple(idx.T)] = True
    for axis in range(4):
        np.logical_or.accumulate(ok, axis=axis, out=ok)
    return ok

counts = Counter()
misses = []
for a,b,c in product(range(1,12,2), repeat=3):
    d = 13-a-b-c
    if d < 2 or a > c:
        continue
    gaps = (a,b,c,d)
    pos = [0,a,a+b,a+b+c]
    counts["rim gap representatives"] += 1
    overlap = pop[rims[:,None,pos] & hands[None,:,None]].reshape(-1,4)
    delta = ((folds[:,None,pos] - np.arange(11)[None,:,None]) % 11).reshape(-1,4)
    for parity in product(range(2), repeat=4):
        p = np.array(parity, dtype=np.int8)
        starts = 2-p
        shape = tuple(5+int(i) for i in p)
        lengths = [2*x+starts[i] for i,x in enumerate(np.ogrid[
            tuple(slice(n) for n in shape)])]
        safe = np.ones(shape, dtype=bool)
        for i,j in combinations(range(4),2):
            arc = pos[j]-pos[i]
            same_parity_arc = arc if arc % 2 == (parity[i]^parity[j]) else 13-arc
            safe &= lengths[i]+lengths[j] >= same_parity_arc

        c11 = upward(np.where(delta % 2 == p, delta, 11-delta), starts, shape)
        kg = upward(np.where(p, 2*overlap+1, 10-2*overlap), starts, shape)
        assert not (c11 & ~kg).any()
        counts["spoke tuples"] += safe.size
        counts["odd-girth safe"] += int(safe.sum())
        counts["C11 map"] += int((safe & c11).sum())
        counts["(11:5) but no C11 map"] += int((safe & kg & ~c11).sum())
        bad = safe & ~kg
        counts["no (11:5)"] += int(bad.sum())
        if bad.any() and len(misses) < 20:
            misses.extend((gaps, tuple(map(int, starts+2*x)))
                          for x in np.argwhere(bad)[:20-len(misses)])
print(dict(counts))
print("First unscaled failures (cyclic rim gaps, spoke lengths):", misses)
```
