```python
from itertools import combinations
from collections import Counter

def test(k, t):
    n = 2*k*t
    V = range(n)

    def match(c, d):
        return {(k*c+j, k*d+j) for j in range(k)}

    arcs = {(k*c+i, k*c+j) for c in range(2*t)
            for i in range(k) for j in range(k) if i != j}
    for c in range(2*t):
        arcs |= match(c, (c+1) % (2*t))
    chords = set().union(*(match(c, c+t) for c in range(t)))
    seam = match(t-1, t)
    arcs |= chords

    full = (1 << n) - 1
    alive = [full ^ sum(1 << x for x in S)
             for s in range(k) for S in combinations(V, s)]

    def rows(edges):
        out, inc = [0]*n, [0]*n
        for x, y in edges:
            out[x] |= 1 << y
            inc[y] |= 1 << x
        return out, inc

    def covers(adj, mask):
        seen = todo = mask & -mask
        while todo and seen != mask:
            bit = todo & -todo
            new = adj[bit.bit_length()-1] & mask & ~seen
            todo = (todo ^ bit) | new
            seen |= new
        return seen == mask

    def blocker(out, inc):
        for mask in alive:
            if not covers(out, mask) or not covers(inc, mask):
                return full ^ mask
        return None

    out, inc = rows(arcs)
    deg = [(inc[x].bit_count(), out[x].bit_count()) for x in V]
    heavy = {(x,y) for x,y in arcs if deg[x][1] > k and deg[y][0] > k}
    q = sum(deg[x][1] == k and deg[y][0] == k for x,y in arcs)
    removable, critical = set(), {}
    for x,y in sorted(arcs):
        out[x] ^= 1 << y
        inc[y] ^= 1 << x
        w = blocker(out, inc)
        if w is None:
            removable.add((x,y))
        else:
            critical[x,y] = w
        out[x] ^= 1 << y
        inc[y] ^= 1 << x

    print(dict(k=k, t=t, n=n, arcs=len(arcs), E=len(arcs)-k*n,
               degree_pairs=dict(Counter(deg)), q=q, h=len(heavy),
               U=len(removable), critical=len(critical),
               critical_heavy=len(heavy-removable), deletion_sets=len(alive),
               intact=blocker(out, inc) is None,
               without_chords=blocker(*rows(arcs-chords)) is None,
               without_seam=blocker(*rows(arcs-seam)) is None,
               exact_arc_identity=(removable == heavy == (chords | seam))),
          flush=True)
    if (k,t) == (3,2):
        print("out_masks", out, "removable", sorted(removable),
              "blocker_for_0_to_1", [x for x in V if critical[0,1] >> x & 1],
              flush=True)

for k,t in [(3,2), (3,3), (3,4), (4,2)]:
    test(k,t)
```
