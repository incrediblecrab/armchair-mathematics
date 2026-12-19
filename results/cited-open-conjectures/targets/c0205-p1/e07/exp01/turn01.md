```python
from itertools import combinations, permutations
from collections import Counter

n, k = 12, 4
V = range(n)
F = (1 << n) - 1
row = [F << (n*u) for u in V]
col = [sum(1 << (n*u+v) for u in V) for v in V]
incident = [row[u] | col[u] for u in V]

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def arc(u, v):
    return 1 << (n*u + v)

def endpoints(b):
    return divmod(b.bit_length()-1, n)

def rows(g):
    return tuple((g >> (n*u)) & F for u in V)

def degrees(g):
    return tuple(((g & row[u]).bit_count(), (g & col[u]).bit_count()) for u in V)

classes = (0,1,2,3,4,5,5,6,6,7,7,7)
quotient = (30,37,88,49,74,196,160,27)
seed = sum(arc(u,v) for u in V for v in V if quotient[classes[u]] >> classes[v] & 1)
deletions = [sum(1 << v for v in s) for j in range(k) for s in combinations(V,j)]
assert len(deletions) == 299

def checks(g, first_failure=False):
    a = rows(g)
    t = tuple(sum(1 << u for u in V if a[u] >> v & 1) for v in V)
    result = []
    for s in deletions:
        live = F ^ s
        start = live & -live
        for adj in (a,t):
            seen = front = start
            while front and seen != live:
                nxt = 0
                for b in bits(front):
                    nxt |= adj[b.bit_length()-1]
                front = nxt & live & ~seen
                seen |= front
            if seen != live:
                if first_failure:
                    return s
                result.append(False)
                break
        else:
            result.append(True)
    return None if first_failure else result

ds = degrees(seed)
assert [u for u in V if ds[u] == (4,4)] == [2,9,10,11]
assert all(checks(seed))
assert all(ds[u][0] == 4 or ds[v][1] == 4 for u,v in map(endpoints,bits(seed)))
print("seed: rows, (out,in), arcs, passed:", rows(seed), ds, seed.bit_count(), 299, flush=True)

# For |S|=3 list all directed cuts X->Y with both sides non-singleton.
# A failure for smaller S also survives padding S to three while keeping
# one unreachable ordered pair. Singleton sides are tested by degrees.
def unions(parts):
    a = [0]*(F+1)
    for m in range(1,F+1):
        b = m & -m
        a[m] = a[m^b] | parts[b.bit_length()-1]
    return a

rs, cs = unions(row), unions(col)
cuts = []
for s in deletions:
    if s.bit_count() != 3:
        continue
    live = F ^ s
    x = (live-1) & live
    while x:
        y = live ^ x
        if x.bit_count() >= 2 and y.bit_count() >= 2:
            cuts.append(rs[x] & cs[y])
        x = (x-1) & live

def cut_system(g):
    d = degrees(g)
    fixed = 0
    for u,(o,i) in enumerate(d):
        if o == k:
            fixed |= row[u]
        if i == k:
            fixed |= col[u]
    crosses = {g & cut for cut in cuts if not (cut & fixed & g)}
    assert 0 not in crosses
    minimal = []
    for c in sorted(crosses, key=int.bit_count):
        h = g ^ c
        # Such a cut is already enforced by the minimum-degree checks.
        if any((h & side).bit_count() < k for side in row+col):
            continue
        if not any((c & d) == d for d in minimal):
            minimal.append(c)
    rem = g & ~fixed
    by_arc = {e: [] for e in bits(rem)}
    for c in minimal:
        if c.bit_count() == 1:
            rem &= ~c
        else:
            for e in bits(c):
                by_arc[e].append(c)
    return rem, by_arc

def search(host):
    rem, by_arc = cut_system(host)
    data = {}
    for e in bits(rem):
        u,v = endpoints(e)
        data[e] = row[u],col[v],incident[u],incident[v],by_arc[e]
    guard = 0
    for i,(o,j) in enumerate(degrees(host)):
        assert o >= k and j >= k and o+j >= 9
        if o+j == 9:
            guard |= incident[i]
    counts = Counter()
    leaves = Counter()
    best = (1000,1000,0,0)
    def visit(g, r, guard, later, depth):
        nonlocal best
        score = r.bit_count()
        counts[depth] += 1
        if (score,-depth) < best[:2]:
            best = (score,-depth,g,r)
        safe = r & ~guard
        if not safe:
            leaves[score] += 1
        todo = safe & later
        # Increasing deletion order visits each mask once. Both criticality
        # and a tight total-degree guard persist under subsequent deletions.
        while todo:
            e = todo & -todo
            todo ^= e
            h = g ^ e
            nr = r ^ e
            ng = guard
            out,ind,iu,iv,affected = data[e]
            if (h & out).bit_count() == k:
                nr &= ~out
            if (h & ind).bit_count() == k:
                nr &= ~ind
            if (h & iu).bit_count() == 9:
                ng |= iu
            if (h & iv).bit_count() == 9:
                ng |= iv
            for c in affected:
                z = h & c
                if z & (z-1) == 0:
                    assert z
                    nr &= ~z
            visit(h,nr,ng,todo,depth+1)
    visit(host,rem,guard,rem,0)
    return counts,leaves,best,rem.bit_count()

global_best = (1000,1000,0,0)
origin = None
total_trials = total_hosts = total_states = 0
for x,ys in [(1,(5,6)),(3,(5,6)),(4,(7,8))]:
    orbits = Counter()
    for y in ys:
        for p in permutations((2,9,10,11,y)):
            total_trials += 1
            cyc = (x,)+p
            a = sum(arc(u,v) for u,v in zip(cyc,cyc[1:]+cyc[:1]))
            if a & seed:
                continue
            # Canonicalize ONLY the host. Individual deletions are unrestricted.
            ren = {v:9+i for i,v in enumerate(w for w in cyc if w in (9,10,11))}
            ren[y] = ys[0]
            orbits[tuple(ren.get(v,v) for v in cyc)] += 1
    print("x, labelled hosts, host orbits:", x,sum(orbits.values()),len(orbits), flush=True)
    total_hosts += sum(orbits.values())
    depth_hist, leaf_hist, root_hist, optimum_hist = Counter(),Counter(),Counter(),Counter()
    for cyc,mult in sorted(orbits.items()):
        host = seed | sum(arc(u,v) for u,v in zip(cyc,cyc[1:]+cyc[:1]))
        counts,leaves,best,root_score = search(host)
        root_hist[root_score] += mult
        optimum_hist[best[0]] += mult
        for d,c in counts.items():
            depth_hist[d] += c*mult
        for r,c in leaves.items():
            leaf_hist[r] += c*mult
        if best[:2] < global_best[:2]:
            global_best, origin = best, cyc
    total_states += sum(depth_hist.values())
    print("host counts by initial/minimum removable:",sorted(root_hist.items()),sorted(optimum_hist.items()))
    print("labelled (host,state) counts by deletion depth:",sorted(depth_hist.items()))
    print("terminal counts by removable:",sorted(leaf_hist.items()),flush=True)

print("trials, admissible labelled hosts, labelled (host,state) pairs:",total_trials,total_hosts,total_states)
assert total_trials == 720 and origin is not None
score,negdepth,g,r = global_best
passed = checks(g)
assert all(passed) and (4,4) not in degrees(g)
witness = {endpoints(e):checks(g^e,True) for e in bits(g)}
actual = sum(arc(u,v) for (u,v),s in witness.items() if s is None)
assert actual == r
print("minimum removable, cycle, deletion depth:", score,origin,-negdepth)
print("expanded rows:",rows(g))
print("degrees (out,in):",degrees(g))
print("strong-4 checks passed:",sum(passed),"/",len(passed))
print("individual removables:",list(map(endpoints,bits(r))))
host = seed | sum(arc(u,v) for u,v in zip(origin,origin[1:]+origin[:1]))
print("deleted from augmented host:",list(map(endpoints,bits(host ^ g))))
if score == 0:
    print("passing vertex-deletion masks:",deletions)
    print("arc -> separating vertex mask:",witness)
```
