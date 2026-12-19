```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import reduce
from operator import xor

def xs(a):
    return reduce(xor, a, 0)

def span(a):
    V = {0}
    for x in a:
        V |= {y ^ x for y in V}
    return V

def packet_reps(r):
    # The binary relations on the augmented columns (w_i,1) form a
    # code of dimension r-2. Its generator-column histogram, up to GL,
    # classifies packet profiles up to affine maps and index permutations.
    t = r - 2
    n = 2*r - 1
    V = range(1 << t)
    maps = []
    for b in permutations(range(1, 1 << t), t):
        if len(span(b)) == 1 << t:
            maps.append(tuple(xs(b[i] for i in range(t) if v >> i & 1) for v in V))
    cache, reps = {}, {}
    for tail in combinations_with_replacement(range(1 << r), t):
        cols = [0]*n
        for j, v in enumerate(tail):
            for i in range(r):
                if v >> i & 1:
                    cols[1+i] |= 1 << j
            if not v.bit_count() & 1:
                cols[0] |= 1 << j
            cols[r+1+j] = 1 << j
        h = tuple(cols.count(v) for v in V)
        if h not in cache:
            orbit = [tuple(h[i] for i in m) for m in maps]
            key = min(orbit)
            cache.update(dict.fromkeys(orbit, key))
        key = cache[h]
        if key not in reps:
            w = (0,) + tuple(1 << i for i in range(r)) + tail
            x = xs(w)
            reps[key] = tuple(sorted(v ^ x for v in w))
    return list(reps.values())

def pairings(indices):
    if not indices:
        yield ()
        return
    a, *rest = indices
    for j,b in enumerate(rest):
        for p in pairings(rest[:j] + rest[j+1:]):
            yield ((a,b),) + p

def examine(r):
    n, E, Q = 2*r-1, r+3, 1 << r
    match = [(s,p) for s in range(n)
             for p in pairings([i for i in range(n) if i != s])]
    orth = [sum(1 << h for h in range(1,Q) if not (h & v).bit_count() & 1)
            for v in range(Q)]
    counts, orbit_stats = Counter(), Counter()
    survivor_examples = []
    reps = packet_reps(r)
    for w in reps:
        normals = 0
        for s,p in match:
            a = (1 << Q)-2
            for i,j in p:
                a &= orth[w[i]^w[j]]
            if a.bit_count() == 1:
                assert a & orth[w[s]]
                normals |= a
        inc = [normals & ~a for a in orth]
        assert all(inc[1:])
        totals = [0]*(E+1)
        example = {}
        def extras(v, once, twice, path):
            k = len(path)
            totals[k] += 1
            example.setdefault(k, path)
            if k < E:
                for u in range(v,Q):
                    a = inc[u]
                    if not a & twice:
                        extras(u, once | a, twice | (once & a), path+(u,))
        extras(1,0,0,())
        m = max(i for i,c in enumerate(totals) if c)
        targets = {2*i+2: {xs(a) for a in combinations(w,i)}
                   for i in range((E-2)//2+1)}
        # A duplicated central lift solves |J|=2. For distinct lifts,
        # jointly translate their halves so the first is 0; |J| is even.
        bad = {0: (), 1: (0,)}
        nodes = Counter()
        def central(u, path):
            k = len(path)
            nodes[k] += 1
            bad.setdefault(k, path)
            if k == E:
                return
            for v in range(u,Q):
                if any((v ^ xs(a)) in tgt
                       for j,tgt in targets.items() if j <= k+1
                       for a in combinations(path,j-1)):
                    continue
                central(v+1, path+(v,))
        central(1,(0,))
        b = max(bad)
        orbit_stats[(normals.bit_count(),m,b)] += 1
        counts["packet orbits"] += 1
        counts["first-filter extras multisets"] += sum(totals)
        counts["both-filter parity profiles"] += sum(totals[i] for i in range(E+1) if E-i <= b)
        if m+b >= E:
            counts["surviving packet orbits"] += 1
            if len(survivor_examples) < 8:
                survivor_examples.append((w, example[m], bad[E-m]))
    print("r",r,dict(counts))
    print("histogram (number of matching normals, max noncentral extras, max bad central lifts):",
          sorted(orbit_stats.items()))
    print("examples (normalized packet parities, noncentral extra parities, central extra halves):",
          survivor_examples, flush=True)

for r in (3,5):
    examine(r)
```
