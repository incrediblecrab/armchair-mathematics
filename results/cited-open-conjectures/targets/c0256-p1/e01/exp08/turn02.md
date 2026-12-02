```python
from itertools import combinations_with_replacement

edges = [(1,2,3),(4,8,12),(5,10,15),(7,14,21),
         (9,18,27),(19,6,25),(28,24,20),(29,26,23)]
assert all((2*r % 32, 3*r % 32) == (s,t) for r,s,t in edges)
assert len({u for edge in edges for u in edge}) == 3*len(edges)

# Check whether the obstruction persists when the number of high bits changes.
def diagonal_bound(H):
    cap = (2*H+2)//3
    def masks(j):
        for d in (range(1) if j == 1 else range(H)):
            for w in range(3):
                M = sum(1 << h for h in range(H) if ((j*h+d) % H + w) % 3)
                deficit = cap - sum(bool((h+w)%3) for h in range(H))
                yield M, deficit
    first, second, third = map(lambda j: list(masks(j)), (1,2,3))
    half = H//2
    low = (1 << half)-1
    min_pack = min_loss = 3*H
    for A, a in first:
        for B, b in second:
            AB = A & B
            for C, c in third:
                hits = AB & C
                pack = ((hits | (hits >> half)) & low).bit_count()
                min_pack = min(min_pack, pack)
                min_loss = min(min_loss, a+b+c+pack)
    return cap, min_pack, min_loss

for H in (4,8,16,32,64,128):
    cap, p, loss = diagonal_bound(H)
    print("H, min packing, min deficit, empty-row-0 bound, unrestricted-row-0 bound, target:",
          H, p, loss, 31*cap-8*loss, 32*cap-8*loss, 20*H)
    if H == 64:
        p64 = p

# For short rows compute the exact local maximum, now including all triples
# of generators from row r, not just triples with three identical generators.
def local_max(H):
    def profiles(translate):
        return sorted({
            sum(1 << ((q+d)%H) for q in range(L) if (q+w)%3)
            for L in range(H+1) for w in range(3)
            for d in (range(H) if translate else range(1))
        }, key=int.bit_count, reverse=True)
    F, G = profiles(False), profiles(True)
    cap = G[0].bit_count()
    best = 2*cap
    for A in F:
        a = A.bit_count()
        if a+2*cap <= best:
            break
        triples = [(sum(1 << k for k in {(x+y)%H,(x+z)%H,(y+z)%H}),
                    1 << ((x+y+z)%H))
                   for x,y,z in combinations_with_replacement(
                       [q for q in range(H) if (A >> q)&1], 3)]
        for B in G:
            ab = a+B.bit_count()
            if ab+cap <= best:
                break
            forbidden = 0
            for pairs,t in triples:
                if B & pairs == pairs:
                    forbidden |= t
            for C in G:
                size = ab+C.bit_count()
                if size <= best:
                    break
                if not C & forbidden:
                    best = size
                    break
    return cap,best

for H in (4,8,16):
    cap,best = local_max(H)
    loss = 3*cap-best
    print("H, exact local maximum, resulting bounds (empty/any row 0), target:",
          H,best,31*cap-8*loss,32*cap-8*loss,20*H)

# For H=64*m split each source row by h mod m. Within each slice the
# 64 possible lifts have the same local diagonal problem (m invertible
# mod 3). Collisions 2h=2h' mod H imply h=h' mod m, so packings from
# different slices are disjoint, even in the doubled row.
print("certified disjoint diagonal cubes per edge for H=64*m:", p64, "* m")
for m in (1,2,4,8,16):
    H = 64*m
    print("H, sliced bounds (empty/any row 0), target:", H,
          31*((2*H+2)//3)-8*p64*m, 32*((2*H+2)//3)-8*p64*m, 20*H)
```
