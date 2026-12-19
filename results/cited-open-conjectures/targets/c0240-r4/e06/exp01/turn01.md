```python
from itertools import combinations
from math import comb

def compositions(n, r):
    for cuts in combinations(range(1, n), r - 1):
        ends = (0,) + cuts + (n,)
        yield tuple(b - a for a, b in zip(ends, ends[1:]))

def shapes(p, r):
    # Quotient only by translation and reflection. Scaling is not needed here.
    # For r <= 3 every permutation of the runs is dihedral.
    for lengths in compositions(7, r):
        if lengths != tuple(sorted(lengths, reverse=True)):
            continue
        perms = []
        for i in range(r):
            for s in (1, -1):
                order = tuple((i + s*j) % r for j in range(r))
                if tuple(lengths[j] for j in order) == lengths:
                    perms.append(tuple((j - (s == -1)) % r for j in order))
        for gaps in compositions(p - 7, r):
            images = [tuple(gaps[j] for j in perm) for perm in perms]
            if gaps != min(images):
                continue
            x, D = 0, []
            for a, g in zip(lengths, gaps):
                D.extend(range(x, x + a))
                x += a + g
            assert x == p
            yield tuple(D), 2*r // images.count(gaps)

def classify(p, D):
    full = (1 << p) - 1
    # W[i] is the bitset of shifts covering the subhole with local mask i.
    W = [full]
    for x in D:
        wx = sum(1 << ((x - y) % p) for y in D)
        W += [w & wx for w in W]
    mvals = [w.bit_count() for w in W]
    hist = [0]*8
    for m in mvals[1:]:
        hist[m] += 1
    T = {m: 1 + sum(hist[m:]) for m in range(3, 8)}
    # In a minimum-witness anchor's m blocks, all 2^|X| subholes
    # of X get counted m times. Every eligible family member is counted.
    possible_m = {m for m in T if hist[m] and 1 + m*(T[m]-1) > 128}
    if not possible_m:
        return 0, 0
    anchors = {}
    for i, (w, m) in enumerate(zip(W, mvals)):
        if m in possible_m:
            shared = 1 << i.bit_count()
            if shared + m*(T[m]-shared) > 128:
                anchors[w] = m
    if not anchors:
        return 0, 0

    H = [0]
    for x in D:
        H += [h | (1 << x) for h in H]
    local = {m: [h for h,z in zip(H,mvals) if z >= m] for m in set(anchors.values())}
    worst = 0
    for w, m in anchors.items():
        pool = set()
        while w:
            bit = w & -w
            w ^= bit
            t = bit.bit_length() - 1
            pool.update(((h << t) & full) | (h >> (p-t)) for h in local[m])
        worst = max(worst, len(pool))
    return (1 if worst <= 128 else 2), worst

print("p  representatives_by_run_count  cheap/direct/unresolved  largest_direct_pool")
totals = [0, 0, 0]
survivors = []
for p in range(11, 109):
    if any(p % q == 0 for q in range(2, 1 + int(p**0.5))):
        continue
    counts, classes, peak = [], [0, 0, 0], 0
    for r in (1, 2, 3):
        nr = weight = 0
        for D, multiplicity in shapes(p, r):
            nr += 1
            weight += multiplicity
            c, worst = classify(p, D)
            classes[c] += 1
            peak = max(peak, worst)
            if c == 2:
                survivors.append((p, D, worst))
        assert weight == comb(6, r-1)*comb(p-8, r-1), (p, r, weight)
        counts.append(nr)
    print(p, counts, classes, peak, flush=True)
    totals = [a+b for a,b in zip(totals,classes)]
print("totals", totals, "unresolved examples", survivors[:30])
```
