```python
from itertools import combinations
from collections import Counter

V = set(range(14))
U, W, S = {7,11,12}, {1,5,6}, {4,13}
EU = {(x,y) for x in U for y in U|S if x != y}
EW = {(x,y) for x in W|S for y in W if x != y}

# Check for saturated twins using only the pins, without choosing the
# other base arcs. Equal closed out-neighborhoods imply a cut obstruction:
# if a->v is the sole crossing R->H, its twin b must be in the separator T.
# Neither R nor b sends an arc into H-{v}; removing (T-{b}) | {v} then
# disconnects the original graph. H-{v} is nonempty since indegree(v)>3.
for c in sorted(U):
    for w in sorted(W):
        P = (EU-{(c,4)}) | (EW-{(13,w)})
        obstruction = []
        for reverse, twins, head in [(False,U-{c},4),(True,W-{w},13)]:
            F = {(y,x) for x,y in P} if reverse else P
            closed = [{a} | {y for x,y in F if x==a} for a in sorted(twins)]
            assert closed[0] == closed[1] and len(closed[0]) == 5
            assert head in closed[0]-twins
            obstruction.extend((head,a) if reverse else (a,head) for a in twins)
        assert len(set(obstruction)) == 4
        print("missing pins", (c,4),(13,w), "forced removable orbits", sorted(obstruction))

rows = [4120,100,521,1044,98,67,42,14352,1601,1412,2316,12432,10369,802]
free = [(0,12),(2,0),(2,3),(3,2),(3,4),(5,0),(6,3),(8,6),(8,9),(8,10),
        (9,2),(9,7),(9,8),(9,10),(10,2),(10,3),(10,8),(10,11),(12,0),(13,8),(13,9)]
ALL = (1<<28)-1
ds = [(d,ALL ^ sum(1<<v for v in d))
      for k in range(3) for d in combinations(range(28),k)]

def flood(adj, start, keep):
    reached = frontier = start
    while frontier:
        neighbors = 0
        while frontier:
            z = frontier & -frontier
            neighbors |= adj[z.bit_length()-1]
            frontier ^= z
        frontier = neighbors & keep & ~reached
        reached |= frontier
    return reached

def first_bad(fwd,rev):
    for d,keep in ds:
        start = keep & -keep
        if flood(fwd,start,keep) != keep or flood(rev,start,keep) != keep:
            return d
    return None

for mask in [628608,644992]:
    flips = {e for i,e in enumerate(free) if mask>>i & 1}
    edges = [(x+14*i,y+14*(i^int((x,y) in flips)))
             for x,row in enumerate(rows) for y in sorted(V) if row>>y&1 for i in (0,1)]
    f,r = [0]*28,[0]*28
    for x,y in edges:
        f[x] |= 1<<y
        r[y] |= 1<<x
    assert first_bad(f,r) is None
    degrees = Counter((f[v].bit_count(),r[v].bit_count()) for v in range(28))
    heavy = {(x,y) for x,y in edges if f[x].bit_count()>3 and r[y].bit_count()>3}
    cuts = {}
    for x,y in edges:
        f[x] ^= 1<<y
        r[y] ^= 1<<x
        cut = first_bad(f,r)
        if cut is not None:
            assert x not in cut and y not in cut
            keep = ALL ^ sum(1<<v for v in cut)
            assert not (flood(f,1<<x,keep)>>y & 1)
            cuts[x,y] = cut
        f[x] ^= 1<<y
        r[y] ^= 1<<x
    mate = lambda v: (v+14)%28
    assert all(((mate(x),mate(y)) in cuts) == ((x,y) in cuts) for x,y in edges)
    print("maximum mask",mask,"flipped base arcs",sorted(flips),
          "deletions passed",len(ds),"degree pairs",dict(degrees),
          "critical arcs",len(cuts),"of",len(edges))
    print("heavy representative cuts, actual lifted endpoints:",
          {e:cuts[e] for e in sorted(heavy & cuts.keys()) if e[0]<14})
    print("removable heavy representatives:",
          [e for e in sorted(heavy-cuts.keys()) if e[0]<14])
```
