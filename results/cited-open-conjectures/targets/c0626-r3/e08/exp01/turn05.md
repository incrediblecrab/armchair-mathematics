```python
from collections import Counter
from operator import itemgetter
import numpy as np

# Independently verify the six-pair obstruction used to discard all
# noncritical fibre profiles and to bound the critical kernel dimension.
def span(rows):
    out = [0]
    for r in rows:
        out += [x ^ r for x in out]
    return out

def pair_placements(cap, k):
    if not cap:
        if k == 0:
            yield ()
        return
    for i in range(max(0, k-sum(cap[1:])), min(k, cap[0])+1):
        for rest in pair_placements(cap[1:], k-i):
            yield (i,) + rest

# Inverse Walsh transform of the 15 freely signed coefficients of size 8.
phase = [sum(((u & x).bit_count() & 1) << (u-1) for u in range(1,16))
         for x in range(16)]
seeds = Counter()
placements = Counter()
unseen = set()
for z in range(1 << 15):
    m = tuple(9 - (z ^ f).bit_count() for f in phase)
    if min(m) < 0:
        continue
    assert sum(m) == 24
    typ = tuple(sorted(v for v in m if v))
    seeds[typ] += 1
    for p in pair_placements(tuple(v//2 for v in m), 6):
        unseen.add(tuple(8*v+i for v,i in zip(m,p)))
        placements[typ] += 1
assert len(unseen) == sum(placements.values())
print("seed profiles, signs, marked pair placements:",
      [(t,seeds[t],placements[t]) for t in sorted(seeds)], flush=True)

# Translation, adjacent coordinate swaps, and one transvection generate AGL(4,2).
gp = [tuple(x ^ 1 for x in range(16)),
      tuple(x ^ ((x & 1) << 1) for x in range(16))]
for j in range(3):
    gp.append(tuple(x ^ (((x >> j ^ x >> (j+1)) & 1) * (3 << j))
                    for x in range(16)))
moves = [itemgetter(*p) for p in gp]
orbits = []
while unseen:
    first = unseen.pop()
    best = first
    todo = [first]
    size = 1
    while todo:
        key = todo.pop()
        for f in moves:
            v = f(key)
            if v in unseen:
                unseen.remove(v)
                todo.append(v)
                size += 1
                best = min(best, v)
    orbits.append((best,size))

wt = np.zeros(1, dtype=np.uint8)
for w in [1]*12 + [2]*6:
    wt = np.concatenate((wt, wt+w))
allowed = ((wt & 1) == 0) & ((wt & 7) != 4)

def extensions(key):
    m = [v//8 for v in key]
    p = [v%8 for v in key]
    cols = ([i for i in range(16) for _ in range(m[i]-2*p[i])] +
            [i for i in range(16) for _ in range(p[i])])
    rows = [(1 << 18)-1] + [sum(((x >> i) & 1) << j for j,x in enumerate(cols))
                               for i in range(4)]
    seed = np.array(span(rows))
    assert len(set(map(int,seed))) == 32 and np.all(wt[seed] % 8 == 0)
    piv = {}
    for r in rows:
        while r.bit_length()-1 in piv:
            r ^= piv[r.bit_length()-1]
        assert r
        piv[r.bit_length()-1] = r
    reps = np.array(span(1 << j for j in range(18) if j not in piv))
    ok = np.all(allowed[reps[:,None] ^ seed], axis=1)
    assert len(ok) == 8192 and ok[0]
    good = set(map(int,np.flatnonzero(ok))) - {0}
    n2 = n3 = 0
    for a in good:
        pa = 1 << (a.bit_length()-1)
        bs = {b for b in good if b > a and not b & pa and b^a in good}
        n2 += len(bs)
        for b in bs:
            pb = 1 << (b.bit_length()-1)
            n3 += sum(1 for c in bs if c>b and not c&pb and c^b in bs)
    return len(good),n2,n3

orbit_counts = Counter()
for key,size in sorted(orbits):
    typ = tuple(sorted(v//8 for v in key if v//8))
    orbit_counts[typ] += 1
    print("seed type", typ, "orbit size", size,
          "allowed quotient subspaces in dimensions 1,2,3:", extensions(key), flush=True)
print("six-pair affine orbit counts:", sorted(orbit_counts.items()))
```
