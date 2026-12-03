```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
import networkx as nx

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def adjacency(n, edges):
    a = [0] * n
    for u, v in edges:
        assert u != v and not (a[u] >> v & 1)
        a[u] |= 1 << v
        a[v] |= 1 << u
    return tuple(a)

def edges_of(a):
    return [(u, v) for u, row in enumerate(a) for v in vertices(row) if u < v]

def reach(a, live, u):
    seen = wave = 1 << u
    while wave:
        nxt = 0
        for v in vertices(wave):
            nxt |= a[v]
        wave = nxt & live & ~seen
        seen |= wave
    return seen

# Generate distinct cubic bases by expansions. Exact isomorphism decides
# duplicates; the independent census sizes certify coverage.
census = {4: [adjacency(4, combinations(range(4), 2))]}
def generate(n, expected):
    reps, buckets = [], defaultdict(list)
    full = (1 << n) - 1
    match = nx.algorithms.isomorphism.categorical_node_match("profile", ())

    def insert(a):
        assert all(r.bit_count() == 3 for r in a)
        if reach(a, full, 0) != full:
            return
        profiles = []
        for u in range(n):
            seen = wave = 1 << u
            p = []
            while wave:
                nxt = internal = 0
                for v in vertices(wave):
                    nxt |= a[v]
                    internal += (a[v] & wave).bit_count()
                p.append((wave.bit_count(), internal))
                wave = nxt & ~seen
                seen |= wave
            profiles.append(tuple(p))
        bucket = buckets[tuple(sorted(profiles))]
        g = nx.Graph()
        g.add_nodes_from((v, {"profile": profiles[v]}) for v in range(n))
        g.add_edges_from(edges_of(a))
        if not any(nx.is_isomorphic(g, h, node_match=match) for h in bucket):
            bucket.append(g)
            reps.append(a)

    for a in census[n - 2]:
        es = edges_of(a)
        for e, f in combinations(es, 2):
            u, v = e
            w, z = f
            i, j = n - 2, n - 1
            insert(adjacency(n, [g for g in es if g not in (e, f)] +
                             [(u,i), (v,i), (w,j), (z,j), (i,j)]))
    for a in census.get(n - 4, ()):
        es = edges_of(a)
        i, j, k, l = range(n - 4, n)
        for e in es:
            u, v = e
            insert(adjacency(n, [g for g in es if g != e] +
                             [(u,i), (i,j), (i,k), (j,k), (j,l), (k,l), (l,v)]))
    # If expansions missed an irreducible base, explore connected 2-switches.
    pos = 0
    while len(reps) < expected and pos < len(reps):
        a = reps[pos]
        pos += 1
        es = edges_of(a)
        for e, f in combinations(es, 2):
            u, v = e
            w, z = f
            if len({u,v,w,z}) != 4:
                continue
            for b, c in ((w,z), (z,w)):
                if not ((a[u] >> b | a[v] >> c) & 1):
                    insert(adjacency(n, [g for g in es if g not in (e,f)] +
                                     [(u,b), (v,c)]))
    assert len(reps) == expected, (n, len(reps), expected)
    census[n] = reps
    print("census", n, len(reps), flush=True)

for n, expected in ((6,2), (8,5), (10,19), (12,85), (14,509)):
    generate(n, expected)

def deletion_masks(n):
    return [sum(1 << v for v in s) for j in range(3)
            for s in combinations(range(n), j)]

def component_cuts(a, deletions):
    full = (1 << len(a)) - 1
    cuts = set()
    for s in deletions:
        remaining = live = full ^ s
        blocks = []
        while remaining:
            u = (remaining & -remaining).bit_length() - 1
            block = reach(a, live, u)
            remaining ^= block
            blocks.append(block)
        if len(blocks) > 1:
            unions = [0]
            for block in blocks:
                unions += [z | block for z in unions]
            cuts.update((z, live ^ z) for z in unions if z and z != live)
    return cuts

def project(mask, side):
    return sum(1 << i for i, v in enumerate(side) if mask >> v & 1)

def criticality_bins(live, witnesses):
    bins = [live]
    for w in witnesses:
        nxt = [0] * (len(bins) + 1)
        for i, b in enumerate(bins):
            nxt[i] |= b & ~w
            nxt[i + 1] |= b & w
        bins = nxt
    return bins

def certificate(d, deletions):
    n = len(d)
    full = (1 << n) - 1
    common_reach = []
    for s in deletions:
        live = full ^ s
        assert all(reach(d, live, u) == live for u in vertices(live))
        common_reach.append((s, live))
    arcs = [(u,v) for u in range(n) for v in vertices(d[u])]
    witnesses = []
    for u, v in arcs:
        h = list(d)
        h[u] ^= 1 << v
        ends = (1 << u) | (1 << v)
        s = next(s for s in deletions if not s & ends
                 and not (reach(h, full ^ s, u) >> v & 1))
        witnesses.append((u,v,s))
    degrees = [(sum(row >> v & 1 for row in d), d[v].bit_count()) for v in range(n)]
    assert set(degrees) == {(3,4), (4,3)}
    print("HIT: arcs", arcs, "degrees (in,out)", degrees,
          "deletion mask / common reachable mask", common_reach,
          "arc / witness mask", witnesses, flush=True)

def experiment(n, ts):
    m = n // 2
    full = (1 << n) - 1
    deletions = deletion_masks(n)
    perms = list(permutations(range(m)))
    universe = (1 << len(perms)) - 1

    # Bit j represents one whole perfect matching, namely perms[j].
    single = [[0] * m for _ in range(m)]
    for j, p in enumerate(perms):
        for i, x in enumerate(p):
            single[i][x] |= 1 << j
    allowed = [[0] * (1 << m) for _ in range(m)]
    for i in range(m):
        for z in range(1, 1 << m):
            b = z & -z
            allowed[i][z] = allowed[i][z ^ b] | single[i][b.bit_length()-1]

    @lru_cache(None)
    def hits(rows, cols):
        if not rows:
            return 0
        b = rows & -rows
        return allowed[b.bit_length()-1][cols] | hits(rows ^ b, cols)

    counts = {t: Counter() for t in ts}
    added_hist = {t: Counter() for t in ts}
    reverse_hist = {t: Counter() for t in ts}
    participating = {t: set() for t in ts}
    printed_hit = False

    for gi, a in enumerate(census[n]):
        cuts = component_cuts(a, deletions)
        sep = [0] * n
        for left, right in cuts:
            for u in vertices(left):
                sep[u] |= right
        if not all(sep):
            continue
        assert all(not (a[u] & sep[u]) for u in range(n))
        bridge_live = {}

        for rest in combinations(range(1,n), m-1):
            # Complementing X and reversing all arcs is a bijection.
            # Count both orientations, with no quotient by base automorphisms.
            xx = (0,) + rest
            X = sum(1 << v for v in xx)
            Y = full ^ X
            t = sum((a[u] & Y).bit_count() for u in xx)
            if t not in counts:
                continue
            yy = tuple(vertices(Y))
            live = universe
            for i, y in enumerate(yy):
                live &= allowed[i][project(sep[y], xx)]
                if not live:
                    break
            if not live:
                continue
            counts[t]["separable_matchings"] += 2 * live.bit_count()
            participating[t].add(gi)

            # A base component is bidirected. Its contraction gives a strongly
            # connected quotient iff every proper component union has an exit.
            rects = {(project(left, yy), project(right, xx)) for left,right in cuts}
            for rows, cols in rects:
                live &= hits(rows, cols)
                if not live:
                    break
            if not live:
                continue
            counts[t]["strong"] += 2 * live.bit_count()

            # An added arc is critical iff it is the only exit from some union.
            witness = [0] * m
            for rows, cols in rects:
                for i in vertices(rows):
                    witness[i] |= allowed[i][cols] & ~hits(rows ^ (1 << i), cols)
            bins = criticality_bins(live, witness)
            assert sum(b.bit_count() for b in bins) == live.bit_count()
            for j, b in enumerate(bins):
                if b:
                    added_hist[t][j] += 2 * b.bit_count()
            if not bins[-1]:
                continue

            crossings = [(y,x) for y in yy for x in vertices(a[y] & X)]
            for y, x in crossings:
                if (y,x) not in bridge_live:
                    base = list(a)
                    base[y] ^= 1 << x  # Keep x -> y.
                    ends = (1 << y) | (1 << x)
                    bridge_live[y,x] = [
                        full ^ s for s in deletions if not s & ends
                        and not (reach(base, full ^ s, y) >> x & 1)]

            for j in vertices(bins[-1]):
                d = list(a)
                for i, x in enumerate(perms[j]):
                    d[yy[i]] |= 1 << xx[x]
                nr = 0
                for y, x in crossings:
                    h = d.copy()
                    h[y] ^= 1 << x
                    nr += any(not (reach(h, surviving, y) >> x & 1)
                              for surviving in bridge_live[y,x])
                reverse_hist[t][nr] += 2
                if nr == t and not printed_hit:
                    certificate(d, deletions)
                    printed_hit = True

    for t in ts:
        assert sum(added_hist[t].values()) == counts[t]["strong"]
        assert sum(reverse_hist[t].values()) == added_hist[t][m]
        print("RESULT", (n,t), "bases with separable matching", len(participating[t]),
              "separable completions", counts[t]["separable_matchings"],
              "strong completions", counts[t]["strong"],
              "critical added arcs histogram", dict(sorted(added_hist[t].items())),
              "all added critical", added_hist[t][m],
              "conditional critical reverse crossings histogram",
              dict(sorted(reverse_hist[t].items())), "hits", reverse_hist[t][t],
              flush=True)

experiment(12, (4,))
experiment(14, (3,5))
```
