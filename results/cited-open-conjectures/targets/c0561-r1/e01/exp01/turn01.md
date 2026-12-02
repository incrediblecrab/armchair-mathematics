```python
import numpy as np
from itertools import combinations

V = 511
pin = 15
def rot(x):
    return (x & 15) | ((x << 1) & 480) | ((x >> 4) & 16)

def orbit(x):
    a = {x}
    for _ in range(4):
        x = rot(x)
        a.add(x)
    return tuple(sorted(a))

def orbits(k):
    return sorted({orbit(sum(1 << i for i in c)) for c in combinations(range(9), k)})

four = [o for o in orbits(4) if o != (pin,)]
three = [o for o in orbits(3) if len(o) == 5]
assert (len(four), len(three)) == (25, 16)
# All four fixed triples are forbidden by the pin. D records deleted moving
# four-orbits. A triple-orbit is available iff its entire blocker mask is in D.
blockers = [
    sum(1 << j for j, o in enumerate(four) if any((x & t[0]) == t[0] for x in o))
    for t in three
]

# Necessary VC test using the selected fours alone: if both sections already
# shatter R using fours, then the glued family shatters R union {10}.
queries = [o[0] for o in four] + [pin]
supports = []
for r in queries:
    masks = set()
    t = r
    while True:
        if (pin & r) != t:
            masks.add(sum(1 << j for j, o in enumerate(four)
                          if any((x & r) == t for x in o)))
        if not t:
            break
        t = (t - 1) & r
    supports.append(sorted(m for m in masks if not any(h != m and (m & h) == h for h in masks)))

pc = np.array([i.bit_count() for i in range(1 << 16)], dtype=np.uint8)
def pop(x):
    return pc[x & 65535] + pc[x >> 16]

# A section has at most 126 - 5*loss members. Target >=211 implies
# joint loss <=8 since both pinned section sizes are 1 modulo 5.
best = np.full(1 << 26, 99, dtype=np.uint8)
counts = np.zeros(9, dtype=np.int64)
min_shattered = np.full(9, 127, dtype=np.int16)
for start in range(0, 1 << 25, 1 << 17):
    D = np.arange(start, start + (1 << 17), dtype=np.uint32)
    loss = pop(D).astype(np.int16)
    for b in blockers:
        loss -= (D & b) == b
    assert loss.min() >= 0
    ok = loss <= 8
    D, loss = D[ok], loss[ok]
    if not len(D):
        continue
    sig = np.zeros(len(D), dtype=np.uint32)
    for i, terms in enumerate(supports):
        shattered = np.ones(len(D), dtype=bool)
        for t in terms:
            shattered &= (D & t) != t
        sig |= shattered.astype(np.uint32) << i
    weight = 5 * pop(sig & ((1 << 25) - 1)).astype(np.int16) + (sig >> 25).astype(np.int16)
    np.minimum.at(min_shattered, loss, weight)
    counts += np.bincount(loss, minlength=9)
    np.minimum.at(best, sig, loss.astype(np.uint8))

print("loss, number of four-orbit configurations, minimum four-sets shattered by fours alone:")
print(list(zip(range(9), counts.tolist(), min_shattered.tolist())), flush=True)
present = np.flatnonzero(best != 99).astype(np.uint32)
cost = best[present].copy()
print("distinct shattering signatures:", len(present), flush=True)

# Subset minima: best[X] becomes the minimum cost of a realized signature
# contained in X. Query the complement to enforce disjoint shattering.
for i in range(26):
    step = 1 << i
    z = best.reshape(-1, 2 * step)
    np.minimum(z[:, step:], z[:, :step], out=z[:, step:])
partner = best[((1 << 26) - 1) ^ present]
ok = (cost.astype(np.int16) + partner <= 8)
print("signatures admitting a relaxed partner at joint loss <=8:", int(ok.sum()))
if ok.any():
    j = np.flatnonzero(ok)[0]
    print("first surviving signature, loss, minimum partner loss:",
          hex(int(present[j])), int(cost[j]), int(partner[j]))
else:
    print("CERTIFIED: even the fours-only marked-five-set test excludes size >=211 in the pinned cyclic model.")
```
