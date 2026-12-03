```python
from itertools import combinations
from collections import Counter
from math import comb

n = 14
V = range(n)
ALL = (1 << n) - 1

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def window(s, w):
    return sum(1 << ((s + j) % n) for j in range(w))

W4 = [window(s, 4) for s in V]
W5 = [window(s, 5) for s in V]
intervals = [(window(s, w), w - 3) for w in range(4, n) for s in V]

def matching(opts):
    if not all(opts):
        return None
    owner = [-1] * n
    def augment(r):
        for c in bits(opts[r]):
            if seen[c]:
                continue
            seen[c] = True
            if owner[c] < 0 or augment(owner[c]):
                owner[c] = r
                return True
        return False
    for r in sorted(V, key=lambda i: opts[i].bit_count()):
        seen = [False] * n
        if not augment(r):
            return None
    return tuple(owner.index(r) for r in V)

def verify(example, hit=False):
    starts, longs, rows, diagonal, missing = example
    owner = {c: r for r, c in enumerate(diagonal)}
    out = [sum(1 << owner[c] for c in bits(rows[r])) ^ (1 << r) for r in V]
    inc = [sum(1 << r for r in V if out[r] >> v & 1) for v in V]
    degree_pairs = [(inc[r].bit_count(), out[r].bit_count()) for r in V]
    assert Counter(degree_pairs) == {(3, 4): 7, (4, 3): 7}

    def reach(adj, root, keep):
        reached = todo = 1 << root
        while todo:
            b = todo & -todo
            new = adj[b.bit_length() - 1] & keep & ~reached
            todo = (todo ^ b) | new
            reached |= new
        return reached

    deletions = [(S, ALL ^ sum(1 << x for x in S))
                 for size in range(3) for S in combinations(V, size)]
    for S, keep in deletions:
        root = (keep & -keep).bit_length() - 1
        assert reach(out, root, keep) == reach(inc, root, keep) == keep

    arcs = [(r, v) for r in V for v in bits(out[r])]
    witnesses, removable = {}, []
    for r, v in arcs:
        modified = out.copy()
        modified[r] ^= 1 << v
        for S, keep in deletions:
            if r not in S and v not in S and not (reach(modified, r, keep) >> v & 1):
                witnesses[r, v] = S
                break
        else:
            removable.append((r, v))
    predicted = {(r, owner[c]) for r in V for c in bits(missing[r])}
    assert set(removable) == predicted
    print("row (start,length):", [(s, 4 + ((longs >> r) & 1)) for r, s in enumerate(starts)])
    print("matched column by row:", diagonal)
    print("strong deletion checks:", len(deletions), "critical arcs:", len(witnesses),
          "removable arcs:", removable)
    if hit:
        print("arc list:", arcs, "degree pairs (in,out):", degree_pairs)
        print("separator by arc:", witnesses)

counts = Counter()
hist = Counter()
best = None
best_example = None

for second in range(1, n):
    for absent in combinations([s for s in V if s not in (0, second)], 2):
        multiplicity = [0 if s in absent else 2 if s in (0, second) else 1 for s in V]
        starts = tuple(s for s in V for _ in range(multiplicity[s]))
        short = [W4[s] for s in starts]
        long = [W5[s] for s in starts]
        counts["start profiles"] += 1
        # Equal-start rows are unordered; list shorter rows first.
        counts["start/length profiles"] += sum(
            comb(10, 7 - a - b) for a in range(3) for b in range(3)
        )
        cover4 = [sum(1 << r for r in V if short[r] >> c & 1) for c in V]
        extra = [sum(1 << r for r in V if (starts[r] + 4) % n == c) for c in V]

        # Each length-5 row changes only the degree at its start + 4.
        base_longs = base_high = 0
        upgrades = []
        for c in V:
            d = cover4[c].bit_count()
            slots = list(bits(extra[c]))[::-1]
            lo, hi = max(0, 4 - d), min(len(slots), 5 - d)
            if lo > hi:
                break
            base_longs |= sum(1 << r for r in slots[:lo])
            if d + lo == 5:
                base_high |= 1 << c
            if hi > lo:
                upgrades.append((1 << slots[lo], 1 << c))
        else:
            need = 7 - base_longs.bit_count()
            if not 0 <= need <= len(upgrades):
                continue
            counts["column degrees pass"] += comb(len(upgrades), need)

            tests = []
            for I, cap in intervals:
                inside4 = sum(1 << r for r in V if not (short[r] & ~I))
                if inside4.bit_count() < cap:
                    continue
                inside5 = sum(1 << r for r in V if not (long[r] & ~I))
                if inside5.bit_count() > cap:
                    break
                tests.append((I, cap, inside4, inside4 ^ inside5))
            else:
                for choice in combinations(upgrades, need):
                    longs = base_longs | sum(rb for rb, cb in choice)
                    high = base_high | sum(cb for rb, cb in choice)
                    assert longs.bit_count() == high.bit_count() == 7
                    tight = []
                    for I, cap, inside4, boundary in tests:
                        inside = inside4 ^ (boundary & longs)
                        size = inside.bit_count()
                        if size > cap:
                            break
                        if size == cap:
                            tight.append((I, inside))
                    else:
                        counts["degrees and expansion pass"] += 1
                        rows = tuple(long[r] if longs >> r & 1 else short[r] for r in V)
                        diagonal = matching([rows[r] & (~high if longs >> r & 1 else high)
                                             for r in V])
                        if diagonal is None:
                            continue
                        counts["degrees, expansion and matching pass"] += 1
                        cover = [cover4[c] | (extra[c] & longs) for c in V]
                        marked = [0] * n
                        for I, inside in tight:
                            for c in bits(I & high):
                                sole = inside & cover[c]
                                if sole & longs and sole.bit_count() == 1:
                                    marked[sole.bit_length() - 1] |= 1 << c
                        missing = tuple(rows[r] & high & ~marked[r] if longs >> r & 1 else 0
                                        for r in V)
                        score = sum(m.bit_count() for m in missing)
                        hist[score] += 1
                        if best is None or score < best:
                            best = score
                            best_example = (starts, longs, rows, diagonal, missing)
                        if score == 0:
                            verify((starts, longs, rows, diagonal, missing), hit=True)

print("anchored counts (not rotation-isomorphism counts):", dict(counts))
print("unmarked 5-to-5 cells -> profile count:", sorted(hist.items()))
print("minimum:", best, "zero-score profiles:", hist[0])
if best_example is not None and best != 0:
    verify(best_example)
```
