```python
from math import comb
from itertools import combinations
from functools import lru_cache
from collections import Counter
import time

# A missing trace on eight block points forbids two consecutive block ranks
# globally. Start with dense distinguished support: zero, one, or two holes
# among the 128 possible A's. No symmetry is imposed on the selected ranks.
D = 127
W = [comb(9, r) for r in range(10)]
ALL = (1 << 10) - 1
rows = range(128)
bits = [1 << a for a in rows]
down = [[a ^ (1 << i) for i in range(7) if a >> i & 1] for a in rows]
up = [[a ^ (1 << i) for i in range(7) if not (a >> i & 1)] for a in rows]
weightmax = [max((W[r] for r in range(10) if m >> r & 1), default=0)
             for m in range(1024)]
faces = []
for I in rows:
    fs = {}
    for a in rows:
        fs[a & I] = fs.get(a & I, 0) | bits[a]
    faces.append(tuple(fs.values()))

tests = {}
for k in (7, 8):
    tests[k] = []
    for I in rows:
        j = k - I.bit_count()
        intervals = tuple(((1 << (10-j))-1) << v for v in range(j+1))
        tests[k].append((I, comb(9, j), intervals))

def propagate(ds):
    d = list(ds)
    # Pass bounds through holes too: even nonadjacent occupied comparable
    # rows need strictly decreasing ranks.
    cap = [9]*128
    for a in rows:
        c = min((cap[b] for b in down[a]), default=9)
        if d[a]:
            m = d[a] & ((1 << (c+1))-1)
            if not m:
                return None
            d[a] = m
            c = m.bit_length()-2
        cap[a] = c
    floor = [0]*128
    for a in reversed(rows):
        f = max((floor[b] for b in up[a]), default=0)
        if d[a]:
            m = d[a] & ~((1 << f)-1)
            if not m:
                return None
            d[a] = m
            f = (m & -m).bit_length()
        floor[a] = f
    return tuple(d)

def direct(table, k):
    total = 0
    for I, mult, intervals in tests[k]:
        covered = {(a & I, v) for a,r in table for v,m in enumerate(intervals)
                   if (m >> r) & 1}
        if len(covered) == len(faces[I])*len(intervals):
            total += mult
    return total

def search(holes, v, nodecap, deadline):
    q = ALL ^ (3 << v)
    visited = set()
    counts = Counter()

    def rec(raw):
        ds = propagate(raw)
        if ds is None or ds in visited:
            return None
        visited.add(ds)
        if len(visited) > nodecap or time.monotonic() > deadline:
            raise TimeoutError
        sizeub = sum(weightmax[m] for m in ds)
        if sizeub <= 8008:
            counts['size'] += 1
            return None

        by_domain = {}
        for a,m in enumerate(ds):
            if m:
                by_domain[m] = by_domain.get(m, 0) | bits[a]

        @lru_cache(None)
        def masks(interval):
            possible = forced = 0
            for m, where in by_domain.items():
                if m & interval:
                    possible |= where
                    if not (m & ~interval):
                        forced |= where
            return possible, forced

        best = None
        for I, _, intervals in tests[8]:
            options = []
            already_missing = False
            for inter in intervals:
                p,f = masks(inter)
                for face in faces[I]:
                    if not face & p:
                        already_missing = True
                        break
                    if not face & f:
                        options.append((face & p, inter))
                if already_missing:
                    break
            if already_missing:
                continue
            if not options:
                counts['forced8'] += 1
                return None
            if best is None or len(options) < len(best):
                best = options

        forced7 = 0
        for I, mult, intervals in tests[7]:
            if all(all(face & masks(inter)[1] for face in faces[I])
                   for inter in intervals):
                forced7 += mult
        if 10*(sizeub-8008)-3*forced7 < 5:
            counts['delta'] += 1
            return None

        if best is not None:
            # Every completion must kill all witnesses of at least one
            # trace of this eight-set. Split on those possibilities.
            for affected, inter in best:
                child = list(ds)
                while affected:
                    b = affected & -affected
                    a = b.bit_length()-1
                    child[a] &= ~inter
                    assert child[a]
                    affected ^= b
                hit = rec(child)
                if hit is not None:
                    return hit
            return None

        free = [a for a,m in enumerate(ds) if m.bit_count() > 1]
        if free:
            a = min(free, key=lambda a: (ds[a].bit_count(), -weightmax[ds[a]]))
            for r in sorted((r for r in range(10) if ds[a] >> r & 1),
                            key=W.__getitem__, reverse=True):
                child = list(ds)
                child[a] = 1 << r
                hit = rec(child)
                if hit is not None:
                    return hit
            return None

        table = [(a,m.bit_length()-1) for a,m in enumerate(ds) if m]
        assert all(not (a != b and a & b == a and r <= s)
                   for a,r in table for b,s in table)
        assert direct(table, 8) == 0 and direct(table, 7) == forced7
        return table

    try:
        table = rec([0 if a in holes else q for a in rows])
        return 'hit' if table is not None else 'excluded', table, len(visited), counts
    except TimeoutError:
        return 'unresolved', None, len(visited), counts

def key(H):
    if not H:
        return ()
    if len(H) == 1:
        return (H[0].bit_count(),)
    a,b = H
    return (*sorted((a.bit_count(), b.bit_count())), (a & b).bit_count())

# Exact width upper bounds before any holes are pinned. A symmetric-chain
# decomposition of B_7 has the following chain lengths and multiplicities.
for v in range(5):
    ws = sorted((W[r] for r in range(10) if r not in (v,v+1)), reverse=True)
    ub = sum(n*sum(ws[:length]) for length,n in [(8,1),(6,6),(4,14),(2,14)])
    print("missing block trace", v, "chain width upper bound", ub)

start = time.monotonic()
stop = start + 265
hit = None
for nh in range(3):
    reps, multiplicity = {}, Counter()
    for H in combinations(rows, nh):
        k = key(H)
        reps.setdefault(k,H)
        multiplicity[k] += 1
    print("holes", nh, "labeled supports", sum(multiplicity.values()),
          "support orbits", len(reps), flush=True)
    stats, labeled, leaves = Counter(), Counter(), Counter()
    unresolved = []
    for k,H in reps.items():
        for v in range(5):  # v=5,...,8 by complementing all 16 coordinates
            if time.monotonic() > stop:
                stats['not run'] += 1
                continue
            status, table, nodes, c = search(H, v, 350, min(stop,time.monotonic()+2))
            stats[status] += 1
            labeled[status] += multiplicity[k]
            leaves.update(c)
            if status == 'unresolved':
                unresolved.append((H,v,nodes))
            if table is not None:
                size = sum(W[r] for _,r in table)
                h7 = direct(table,7)
                print("SECTION HIT", H,v,size,h7,10*(size-8008)-3*h7,table,flush=True)
                hit = table
                break
        if hit is not None:
            break
    print("branch counts",dict(stats),"labeled support/v counts",dict(labeled),
          "prunes",dict(leaves),"unresolved examples",unresolved[:12],flush=True)
    if hit is not None or time.monotonic() > stop:
        break
```
