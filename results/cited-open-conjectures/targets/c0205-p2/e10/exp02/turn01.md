```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx

# Each consecutive triple is indexed cyclically. The seam is 0,1,2.
def rot(v, i):
    return v - v % 3 + (v % 3 + i) % 3

def orbit(u, v):
    return tuple((rot(u, i), rot(v, i)) for i in range(3))

edges = [(0,3), (1,3), (0,6), (3,6), (3,7), (3,9), (6,9), (7,9), (9,10)]
reps = [a for u, v in edges for a in ((u,v), (v,u))]
orbits = [orbit(*a) for a in reps]
seam = [orbit(0,1), orbit(1,0)]
host = nx.Graph(e for u, v in edges + [(0,1)] for e in orbit(u,v))
assert nx.is_isomorphic(host, nx.icosahedral_graph())
assert len(set(e for orb in orbits + seam for e in orb)) == 60

def deletions(n):
    return [sum(1 << v for v in s) for k in range(3)
            for s in combinations(range(n), k)]

ds = deletions(12)
w = len(ds)
allbits = (1 << w) - 1
broadcast = sum(1 << (w * j) for j in range(12))
alive = [sum(1 << j for j, d in enumerate(ds) if not (d >> v & 1))
         for v in range(12)]
diag = [alive[v] << (w*v) for v in range(12)]
def cell(u, v):
    return (alive[u] & alive[v]) << (w*v)
initial = [[(u, cell(u,v)) for u,v in orb] for orb in orbits]

# For each deleted seam set T and ordered cut of the surviving seam,
# find the cheapest private deletion blocking all paths across that cut.
cuts = []
for t in (0, 1, 2, 4):
    live = 7 ^ t
    layers = tuple(sum(1 << j for j,d in enumerate(ds)
                       if d & 7 == t and (d >> 3).bit_count() == h)
                   for h in range(3 - t.bit_count()))
    for left in range(1, 8):
        if left & ~live or left == live:
            continue
        cross = tuple((u,v) for u in range(3) for v in range(3)
                      if left >> u & 1 and (live ^ left) >> v & 1)
        cuts.append((cross, layers, 3 - t.bit_count()))
assert len(cuts) == 12

def profile(rows):
    # Warshall: lane v of row u holds 79 reachability bits, one per deletion.
    r = rows.copy()
    for k in range(12):
        rk = r[k]
        shift = w*k
        for i, ri in enumerate(r):
            r[i] = ri | (rk & (broadcast * ((ri >> shift) & allbits)))
    from_seam = r[0] | r[1] | r[2]
    for v in range(3,12):
        to_seam = r[v] | (r[v] >> w) | (r[v] >> (2*w))
        if (to_seam & allbits) != alive[v]:
            return None
        if ((from_seam >> (w*v)) & allbits) != alive[v]:
            return None
    costs = []
    for cross, layers, _ in cuts:
        path = 0
        for u,v in cross:
            path |= r[u] >> (w*v)
        costs.append(next((h for h,b in enumerate(layers) if b & ~path), 3))
    return tuple(costs)

def constraints(seam_arcs):
    return tuple(j for j,(cross,_,_) in enumerate(cuts)
                 if not any(a in seam_arcs for a in cross))

@lru_cache(None)
def compatible(p, q, required):
    return (p is not None and q is not None and
            all(p[j] + q[j] >= cuts[j][2] for j in required))

outbits = [sum(1 << j for j,(u,v) in enumerate(reps) if u//3 == g)
           for g in range(4)]
inbits = [sum(1 << j for j,(u,v) in enumerate(reps) if v//3 == g)
          for g in range(4)]
def degree_ok(o, i):
    return min(o,i) == 3 and max(o,i) > 3

degree_counts = Counter()
groups = defaultdict(list)
for mask in range(1 << 18):
    outd = [(mask & b).bit_count() for b in outbits]
    ind = [(mask & b).bit_count() for b in inbits]
    if not all(degree_ok(outd[g], ind[g]) for g in (1,2,3)):
        continue
    degree_counts[outd[0], ind[0]] += 1
    present = [j for j in range(18) if mask >> j & 1]
    rows = diag.copy()
    for j in present:
        for u,b in initial[j]:
            rows[u] |= b
    p = profile(rows)
    if p is None:
        continue
    removed = []
    for j in present:
        u,v = reps[j]
        if (u >= 3 and outd[u//3] == 3) or (v >= 3 and ind[v//3] == 3):
            removed.append(None)  # deleting the other two neighbors kills access
        else:
            b = cell(u,v)
            rows[u] ^= b          # remove only the representative
            removed.append(profile(rows))
            rows[u] ^= b
    groups[outd[0], ind[0], p].append((mask, tuple(removed)))

print("private-degree-valid caps, access-valid caps, classes:",
      sum(degree_counts.values()), sum(map(len,groups.values())), len(groups),
      flush=True)

@lru_cache(None)
def side_hist(group, partner_profile, required):
    counts, examples = Counter(), {}
    for mask, removed in groups[group]:
        key = (len(removed), sum(not compatible(p, partner_profile, required)
                                 for p in removed))
        counts[key] += 1
        examples.setdefault(key, mask)
    return [(n,c,m,examples[n,c]) for (n,c),m in counts.items()]

hist = Counter()
best = None
for s in range(4):
    dirs = [j for j in range(2) if s >> j & 1]
    z = len(dirs)
    arcs = {a for j in dirs for a in seam[j]}
    required = constraints(arcs)
    dropped = [constraints(arcs - {seam[j][0]}) for j in dirs]
    degree_pairs = sum(na*nb for (o,i),na in degree_counts.items()
                       for (oo,ii),nb in degree_counts.items()
                       if degree_ok(o+oo+z, i+ii+z))
    local = Counter()
    for a in groups:
        for b in groups:
            if not degree_ok(a[0]+b[0]+z, a[1]+b[1]+z):
                continue
            if not compatible(a[2], b[2], required):
                continue
            seam_critical = sum(not compatible(a[2], b[2], d) for d in dropped)
            for n,c,m,x in side_hist(a, b[2], required):
                for nn,cc,mm,y in side_hist(b, a[2], required):
                    total, critical = n+nn+z, c+cc+seam_critical
                    local[total,critical] += m*mm
                    record = (total-critical, -critical, x, y, s)
                    if best is None or record < best:
                        best = record
    hist.update(local)
    print("seam, degree-valid ordered pairs, strong pairs, minimum dispensable:",
          s, degree_pairs, sum(local.values()),
          min((n-c for n,c in local), default=None), flush=True)

print("ordered pairs by (present arc orbits, critical arc orbits):", sorted(hist.items()))
print("fully critical:", sum(m for (n,c),m in hist.items() if n == c))
if best is not None:
    deficit, negcrit, x, y, s = best
    print("best (dispensable, critical, cap A mask, cap B mask, seam mask):",
          (deficit,-negcrit,x,y,s))
    expanded = []
    for name, mask, offset in (("A",x,0), ("B",y,9)):
        for j,orb in enumerate(orbits):
            if mask >> j & 1:
                expanded.append((name+str(j), tuple(
                    (u + offset*(u>=3), v + offset*(v>=3)) for u,v in orb)))
    expanded += [("S"+str(j),orb) for j,orb in enumerate(seam) if s >> j & 1]
    g, gt = [0]*21, [0]*21
    for _,orb in expanded:
        for u,v in orb:
            assert not (g[u] >> v & 1)
            g[u] |= 1 << v
            gt[v] |= 1 << u
    print("degree histogram (out,in):", sorted(Counter(
        (o.bit_count(),i.bit_count()) for o,i in zip(g,gt)).items()))
    assert all(degree_ok(o.bit_count(),i.bit_count()) for o,i in zip(g,gt))

    def reach(rows, root, live):
        seen = todo = 1 << root
        while todo:
            b = todo & -todo
            new = rows[b.bit_length()-1] & live & ~seen
            todo = (todo ^ b) | new
            seen |= new
        return seen

    ds21 = deletions(21)
    full = (1 << 21)-1
    for d in ds21:
        live = full ^ d
        root = (live & -live).bit_length()-1
        assert reach(g,root,live) == reach(gt,root,live) == live
    witnesses, dispensable = [], []
    for name,orb in expanded:
        u,v = orb[0]
        g[u] ^= 1 << v
        for d in ds21:
            if d & ((1 << u) | (1 << v)):
                continue
            r = reach(g,u,full ^ d)
            if not (r >> v & 1):
                witnesses.append((name,u,v,tuple(i for i in range(21) if d >> i & 1),r))
                break
        else:
            dispensable.append((name,u,v))
        g[u] ^= 1 << v
    assert (len(dispensable), -len(witnesses)) == best[:2]
    print("direct full-graph checks:", len(ds21), "strong deletions; dispensable:", dispensable)
    print("critical witnesses (orbit,tail,head,separator,reachable mask):", witnesses)
    if not dispensable:
        print("COUNTEREXAMPLE arc list:", sorted(a for _,orb in expanded for a in orb))
```
