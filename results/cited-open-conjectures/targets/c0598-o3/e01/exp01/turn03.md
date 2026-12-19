```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache

# Largest P6-free test size for each mask that survived at n=6.
limits = {m:12 for m in
    "073 077 111 115 151 155 313 330 331 333 335 337 353 357 370 371 373 375 377 511 515 551 555 700 703 707 713 717 730 731 733 735 737 753 757 770 771 773 775 777".split()}
for n, group in [(6,"633 636 673 677"), (7,"637"), (8,"336 376 616 656 736 776")]:
    limits.update(dict.fromkeys(group.split(), n))

# Translate the first cop to layer 0 and rename ground labels so its pair
# is {1,2}. Any triple uses at most six labels, even when n > 6.
pool = list(product(range(6), combinations(range(1,7),2)))
templates = list(combinations_with_replacement(range(len(pool)),2))

@lru_cache(None)
def geometry(n):
    V = list(product(range(6),combinations(range(1,n+1),2)))
    rows = []
    for layer,A in pool:
        blocks = [[0]*3 for _ in range(4)]
        for j,(h,B) in enumerate(V):
            delta = abs(layer-h)
            d = min(delta,6-delta)
            t = int(A[0] in B) + int(A[1] in B)
            blocks[d][t] |= 1 << j
        assert blocks[0][2].bit_count() == 1
        rows.append(blocks)
    return rows,(1 << len(V))-1

masks = sorted(limits)
covers = [0]*len(templates)
for j,m in enumerate(masks):
    rows,full = geometry(limits[m])
    adjtypes = [(0,0),(0,2)] + [(d,t) for d in (1,2,3) for t in (0,1,2)
                                if (int(m[d-1]) >> t) & 1]
    closed = [sum(row[d][t] for d,t in adjtypes) for row in rows]
    for i,(b,c) in enumerate(templates):
        if closed[0] | closed[b] | closed[c] == full:
            covers[i] |= 1 << j

reachable = 0
for covered in covers:
    reachable |= covered
exceptions = [m for j,m in enumerate(masks) if not (reachable >> j) & 1]
print("No dominating triple at largest P6-free test size:",exceptions)
assert exceptions == ["700"]

# Produce a compact auditable list of cop placements. Domination descends
# to every smaller n >= 6 since these placements use labels 1 through 6.
uncovered = reachable
while uncovered:
    i = max(range(len(covers)),key=lambda i:(covers[i] & uncovered).bit_count())
    b,c = templates[i]
    new = covers[i] & uncovered
    print((pool[0],pool[b],pool[c]),":",
          " ".join(m for j,m in enumerate(masks) if (new >> j) & 1))
    uncovered ^= new

# 700: start in layers 0,2,4. For a robber in an even layer i, keep
# the cop in i and move the other two to i-1 and i+1. Verify complete
# coverage of all robber replies, without relying on within-layer edges.
for i in (0,2,4):
    others = [(i+2)%6,(i-2)%6]
    dest = [(i+1)%6,(i-1)%6]
    near = lambda x,y: (x-y)%6 in (1,5)
    assert all(near(x,y) for x,y in zip(others,dest))
    assert all(any(near(r,c) for c in [i]+dest) for r in [i]+dest)
print("700: every odd-layer start is captured on move 1;",
      "every even-layer start is captured by move 2.")
```
