```python
from itertools import product, combinations_with_replacement
from collections import Counter

# Root a in A and c in C. H initially contains A x B and C x D.
# In (G-ac)[S]-K the two endpoint components contain a and c.
# All other components of a maximal Tutte barrier are odd.
def run(p, q):
    sizes = (p, 12-p, q, 12-q)
    starts = (0, p, 12, 12+q)
    cells = tuple(((1 << n)-1) << i for n, i in zip(sizes, starts))
    a, c = 0, 12
    base = tuple(next(cells[j ^ 1] for j in range(4) if cells[j] >> v & 1)
                 for v in range(24))
    cap_a, cap_c = 9-sizes[1], 9-sizes[3]
    counts = Counter()
    profiles = Counter()
    examples = {}
    alloc = {n: [v for v in product(range(n+1), repeat=4) if sum(v)==n]
             for n in range(11)}

    def forbidden(adj):
        # The larger side of a 13-biclique has at least 7 vertices.
        # Enumerate intersections of neighborhoods that are still that large.
        intersections = set()
        for row in set(adj):
            if row.bit_count() >= 7:
                intersections.update(t for m in tuple(intersections)
                                     if (t := row & m).bit_count() >= 7)
                intersections.add(row)
        return any(m.bit_count() + sum((row & m) == m for row in adj) >= 13
                   for m in intersections)

    def visit(h, lens, rest, masks, budget_a, budget_c, vectors):
        i = len(masks)
        if i < len(lens):
            for v in alloc[lens[i]]:
                if any(t > r for t,r in zip(v,rest)):
                    continue
                if i > 2 and lens[i] == lens[i-1] and v < vectors[-1]:
                    continue
                cost_a = lens[i]-v[1] if i != 0 else 0
                cost_c = lens[i]-v[3] if i != 1 else 0
                if cost_a > budget_a or cost_c > budget_c:
                    continue
                mask = sum(((1 << t)-1) << (s+n-r)
                           for s,n,r,t in zip(starts,sizes,rest,v))
                if i < 2:
                    mask |= 1 << (a,c)[i]
                visit(h, lens, tuple(r-t for r,t in zip(rest,v)), masks+(mask,),
                      budget_a-cost_a, budget_c-cost_c, vectors+(v,))
            return
        counts[h,"capacity"] += 1
        union = sum(masks)
        assert union.bit_count() == 12-h
        adj = list(base)
        for group in masks:
            z = group
            while z:
                bit = z & -z
                z -= bit
                j = bit.bit_length()-1
                adj[j] |= union ^ group
        adj[a] &= ~(1 << c)
        adj[c] &= ~(1 << a)
        if any(m.bit_count() > 9 for m in adj):
            return
        counts[h,"degree"] += 1
        if forbidden(adj):
            return
        counts[h,"survive"] += 1
        key = (h, lens[0]+1, lens[1]+1, lens[2:])
        profiles[key] += 1
        examples.setdefault(key, vectors)

    for h in range(6):
        for other in combinations_with_replacement(range(1,11,2), h):
            free = 10-h-sum(other)
            for x in range(0, free+1, 2):
                y = free-x
                assert y % 2 == 0
                visit(h, (x,y)+other, (p-1,12-p,q-1,12-q), (),
                      cap_a, cap_c, ())
    print("small shores", p,q, "rows=(h,endpoint-budget,all-degrees,no-13-biclique)")
    print([(h, *(counts[h,s] for s in ("capacity","degree","survive")))
           for h in range(6)])
    print("surviving component-size profiles and allocation-orbit counts:",
          sorted(profiles.items()))
    if p == q == 5:
        print("first cell-allocation vectors by profile:", sorted(examples.items()))

# A bad half has a Tutte set K with at least |K|+2 odd components.
# If K is nonempty, delete one of its vertices: at least three odd
# components must remain unmatched, contrary to a 5-matching on that 11-set.
# With K empty, deleting a vertex of any even component likewise fails;
# and deleting any vertex of either odd component must leave it matchable.
print("bad-half odd split sizes allowed by Delta(H)<=9:",
      [(i,12-i) for i in range(1,7,2) if max(i,12-i)<=9])

# For a forbidden biclique (P,T), |P| odd. Each (P union T)-x for x in T
# is bad, so its opposite R+x is bad. Removing x from its factor-critical
# shore leaves a perfectly matchable graph, so G[R] has the same unique
# odd component O for every x. O has no G-edges to T or to R outside O.
print("13-biclique degree-feasible (|P|,|T|,|O|):",
      [(p,13-p,o) for p in range(1,13,2) for o in range(1,12,2)
       if 14 <= p+o-1 and p+o <= 9])
for pair in ((3,3),(3,5),(5,5)):
    run(*pair)
```
