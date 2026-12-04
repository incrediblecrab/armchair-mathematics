```python
# Test the same three-lap geodesic family on *all* relative window layouts.
# Forget the utilities and even allow arbitrary parities for inactive items.
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations

@lru_cache(None)
def meta(r):
    n = len(r)
    pos, pref = [0]*n, [0]
    for j, x in enumerate(r):
        pos[x] = j
        pref.append(pref[-1] | (1 << x))
    return tuple(pos), tuple(pref)

@lru_cache(None)
def descents(r, target):
    rank = meta(target)[0]
    return tuple((j, r[j], r[j+1], r[:j]+(r[j+1],r[j])+r[j+2:])
                 for j in range(len(r)-1) if rank[r[j]] > rank[r[j+1]])

def test(entry, tri, cyc, L):
    n = len(entry[0])
    T = sum(1 << x for x in tri)
    perm = list(range(n))
    for x,y in zip(cyc,cyc[1:]+cyc[:1]):
        perm[x] = y
    target = tuple(tuple(perm[x] for x in r) for r in entry)

    # Inactive = outside both windows. Such an item is never crossed.
    # C[z] = parity of the number of inactive items above z in either bid.
    # The three marked items share C because inactive items are outside
    # their entire interval in each bid. All other C's are left free.
    group = {x: 0 for x in tri}
    for j,x in enumerate(x for x in range(n) if x not in tri):
        group[x] = j+1
    num = 1 << (n-2)
    full = (1 << num)-1
    allow = []
    for z in range(n):
        one = sum(1 << a for a in range(num) if (a >> group[z]) & 1)
        allow.append((full ^ one, one))

    layer = {entry: full}
    for depth in range(L):
        nxt = {}
        for s, assignments in layer.items():
            for i in (0,1):
                _, own = meta(s[i])
                pos, opp = meta(s[1-i])
                for j,x,y,r in descents(s[i], target[i]):
                    lo,hi = sorted((pos[x],pos[y]))
                    z = s[1-i][lo]
                    U = own[j] | opp[lo]
                    # If the swap changes ownership, its first differing
                    # pick is immediately after precisely U plus its
                    # inactive part. Its turn must belong to this mover.
                    cond = assignments & allow[z][i ^ (U.bit_count() & 1)]
                    if not cond:
                        continue
                    if ((T >> x) & (T >> y) & 1):
                        # Every opponent item between two marks is active.
                        # If none survives U, the next pick takes the other
                        # mark in each run, so no outside item changes hands.
                        between = opp[hi] & ~opp[lo+1]
                        if not (between & ~U):
                            continue
                    q = (s[0],r) if i else (r,s[1])
                    nxt[q] = nxt.get(q,0) | cond
        if not nxt:
            return depth, 0
        layer = nxt
    assert set(layer) == {target}
    return L, layer[target].bit_count()

hist = {L:Counter() for L in (8,10,12)}
sizes = Counter()
example = {}
for n in range(4,8):
    ident = tuple(range(n))
    for r in permutations(ident):
        p = meta(r)[0]
        for tri in combinations(ident,3):
            a,b,c = tri
            d1 = c-a
            if d1 not in (3,4):
                continue
            lo,hi = min(p[x] for x in tri),max(p[x] for x in tri)
            d2 = hi-lo
            if d2 not in (3,4):
                continue
            if len(set(ident[a:c+1]) | set(r[lo:hi+1])) != n:
                continue
            L = 2*(d1+d2-2)
            for cyc in (tri,(a,c,b)):
                depth, num_parities = test((ident,r), tri, cyc, L)
                hist[L][depth] += 1
                sizes[n,L] += 1
                if depth == L and L not in example:
                    example[L] = (ident,r,cyc,num_parities)
    descents.cache_clear()
    meta.cache_clear()
print("layout/orientation counts by (active items,lap length):",sorted(sizes.items()))
for L,h in hist.items():
    print("period",3*L,"layouts by maximum reachable first-lap depth",sorted(h.items()),
          "complete relaxed layouts",h[L],"first if any",example.get(L))
```
