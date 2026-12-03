```python
from itertools import combinations, permutations
from collections import Counter
from random import Random

F = [(0,2,4), (0,3,5), (1,2,5), (1,3,4)]
E = [(u,v) for u in range(6) for v in range(6)
     if u % 3 != v % 3 and max(u,v) >= 3]
assert len(E) == 18
idx = {e:i for i,e in enumerate(E)}
inc = [sum(1 << i for i,(u,v) in enumerate(E) if j in (u,v))
       for j in (3,4,5)]
match = [[sum(1 << idx[(v,u) if rev else (u,v)]
              for u,v in enumerate(p)) for p in permutations((3,4,5))
          if all(u != v % 3 for u,v in enumerate(p))] for rev in (0,1)]
P = []
local_degrees = 0
for m in range(1 << 18):
    if any((m & a).bit_count() < 7 for a in inc):
        continue
    local_degrees += 1
    if all(any(m & a == a for a in side) for side in match):
        P.append(tuple(e for i,e in enumerate(E) if m >> i & 1))
print("one cap: degree filter, then both matchings:", local_degrees, len(P))
assert len(P) == 107

def rows(n, arcs):
    a = [0]*n
    for u,v in arcs:
        a[u] |= 1 << v
    return a

def reach(a, u, live):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        new = a[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def deletion_masks(n):
    return [sum(1 << v for v in s) for k in range(3)
            for s in combinations(range(n), k)]

# Every other cap supplies at least these terminal-to-terminal paths,
# regardless of its chosen pattern. Intersect reachability, not arc sets.
common = {}
for d in deletion_masks(6):
    live = 63 ^ d
    r = [live & 7 if live >> u & 1 else 0 for u in range(3)]
    for p in P:
        a = rows(6,p)
        for u in range(3):
            if live >> u & 1:
                r[u] &= reach(a,u,live)
    common[d] = r

def embedding(i):
    return F[i] + tuple(range(6+3*i, 9+3*i))

def local_bound(t):
    n = 6+3*t
    scenarios = set()
    for d in deletion_masks(n):
        base = [0]*9
        for i in range(1,t):
            z = embedding(i)
            mask = sum(((d >> v) & 1) << j for j,v in enumerate(z))
            for u, rr in enumerate(common[mask]):
                base[z[u]] |= sum(1 << z[v] for v in range(3) if rr >> v & 1)
        scenarios.add((511 & ~d, tuple(base)))
    z = embedding(0)
    hist = Counter()
    best = None
    for h,p in enumerate(P):
        arcs = [(z[u],z[v]) for u,v in p]
        local = rows(9,arcs)
        always = set(arcs)
        for live,b in scenarios:
            a = [x|y for x,y in zip(local,b)]
            for u,v in tuple(always):
                if not (live >> u & live >> v & 1):
                    continue
                a[u] ^= 1 << v
                if not (reach(a,u,live) >> v & 1):
                    always.remove((u,v))
                a[u] ^= 1 << v
        hist[len(always)] += 1
        if best is None or len(always) < best[0]:
            best = len(always), h, sorted(always)
    print("caps",t,"projected deletion scenarios",len(scenarios),
          "guaranteed dispensable arcs per focal cap:",sorted(hist.items()),
          "minimum example (count,pattern,arcs):",best, flush=True)

def strong(a, dels):
    n = len(a)
    rev = [0]*n
    for u,r in enumerate(a):
        while r:
            b = r & -r
            rev[b.bit_length()-1] |= 1 << u
            r ^= b
    for d in dels:
        live = ((1 << n)-1) ^ d
        root = (live & -live).bit_length()-1
        if reach(a,root,live) != live or reach(rev,root,live) != live:
            return False
    return True

def degrees(a):
    return [(x.bit_count(),sum(r >> u & 1 for r in a)) for u,x in enumerate(a)]

rng = Random(26014979)
core = [(u,v) for u in range(6) for v in range(6) if u//2 != v//2]
for t in (3,4):
    local_bound(t)
    n = 6+3*t
    ds = deletion_masks(n)
    scores = Counter()
    best = None
    for trial in range(16):
        pats = [rng.randrange(len(P)) for _ in range(t)]
        arcs = core.copy()
        for i,h in enumerate(pats):
            z = embedding(i)
            arcs.extend((z[u],z[v]) for u,v in P[h])
        a = rows(n,arcs)
        assert strong(a,ds) and (3,3) not in degrees(a)
        order = core.copy()
        rng.shuffle(order)
        for u,v in order:
            a[u] ^= 1 << v
            if (any(min(pair)<3 or pair==(3,3) for pair in degrees(a))
                    or not strong(a,ds)):
                a[u] ^= 1 << v
        deg = degrees(a)
        heavy = [(u,v) for u,v in arcs if a[u] >> v & 1
                 and deg[u][0] > 3 and deg[v][1] > 3]
        unwitnessed = []
        for u,v in heavy:
            a[u] ^= 1 << v
            if strong(a,ds):
                unwitnessed.append((u,v))
            a[u] ^= 1 << v
        scores[len(unwitnessed)] += 1
        record = (len(unwitnessed),len(heavy),tuple(a),tuple(unwitnessed))
        if best is None or record < best:
            best = record
    print("caps",t,"deletions checked per graph",len(ds),
          "sample score histogram",sorted(scores.items()),
          "best (dispensable,heavy,outmasks,dispensable arcs)",best,flush=True)
```
