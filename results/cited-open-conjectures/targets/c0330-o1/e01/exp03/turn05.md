```python
from itertools import combinations, permutations
from collections import Counter

# Independent check of the f=4,5 bottleneck: count how many core deletions
# can be repaired simultaneously, even granting every possible triple leaf.
def columns(f, lo=1):
    if f == 0:
        yield ()
        return
    for m in range(lo, 16):
        if m.bit_count() <= f:
            for tail in columns(f - m.bit_count(), m):
                yield (m,) + tail

maps = [[sum(1 << p[i] for i in range(4) if m >> i & 1)
         for m in range(16)] for p in permutations(range(4))]

def shapes(f):
    for cols in columns(f):
        if any(tuple(sorted(p[m] for m in cols)) < cols for p in maps):
            continue
        edges = [(i,4+j) for j,m in enumerate(cols)
                 for i in range(4) if m >> i & 1]
        labels = sorted({x for edge in edges for x in edge})
        yield cols, frozenset((labels.index(x),labels.index(y)) for x,y in edges)

def support(F):
    return {x for e in F for x in e}

def fits(F, e):
    rest = F - {e}
    return (len(support(rest)) <= 4 or
            any(len(support([uv for uv in rest if z not in uv])) <= 3
                for z in support(F) if e is None or z not in e))

def repair_options(F, e, d, allow_double):
    # Return (works without the double, possible placements of the double).
    other = F - {e}
    good = set()
    for r in combinations(range(d),4):
        for z in (None, *r):
            if z in e or (z is not None and not allow_double):
                continue
            t = set(r) - {z}
            # D-r is the center. All retained core vertices must see it.
            if any(z not in uv and not t.issuperset(uv) for uv in other):
                continue
            for order in permutations(t):
                if order[0] > order[-1]:
                    continue
                links = {tuple(sorted(uv)) for uv in zip(order,order[1:])}
                if t.issuperset(e) and e not in links:
                    continue
                # Four core vertices and two optimistic terminal leaves.
                if len(t) == 4 and not links & other:
                    return True, set()
                if not allow_double:
                    continue
                # The only nonterminal independent vertex must have the
                # unique size-two mask. Bridging a gap uv fixes that mask
                # exactly to r minus {u,v}. The other independent vertices
                # are one terminal leaf (4 cores) or two (3 cores).
                for gap in links - {e}:
                    if not (links - {gap}) & other:
                        good.add(tuple(sorted(set(r) - set(gap))))
    return False, good

for f in (4,5):
    hist = Counter()
    for cols,F in shapes(f):
        if not fits(F,None) or not all(fits(F,e) for e in F):
            continue
        h = len(support(F))
        d = max(8, h + (6 if f == 5 else 4))
        options = [repair_options(F,e,d,f == 5) for e in F]
        # Up to two new labels for a mask and four more for r suffice.
        placements = [None, *combinations(range(h+2),2)] if f == 5 else [None]
        best = max(sum(free or p in masks for free,masks in options)
                   for p in placements)
        hist[best] += 1
        if f == 5 or best == f:
            print("f, column masks, maximum optimistic core repairs:",
                  f, cols, best)
    print("f =", f, "histogram {maximum repairs: number of shapes}:", dict(sorted(hist.items())))
    assert hist[f] == (1 if f == 4 else 0)
```
