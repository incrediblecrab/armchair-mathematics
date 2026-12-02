```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import random

rng = random.Random(261014979)
bit = [1 << i for i in range(40)]

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def transpose(rows, n):
    return tuple(sum(bit[i] for i, r in enumerate(rows) if r & bit[j])
                 for j in range(n))

def aa():
    return tuple(31 ^ sum(bit[j] for j in rng.sample(range(5), 2 if i < 2 else 1))
                 for i in range(5))

def margins(a, b):
    return (tuple(5 - r.bit_count() for r in b),
            tuple(5 - r.bit_count() for r in transpose(a, 5)))

row_choices = [[m for m in range(32) if m.bit_count() == d] for d in range(6)]

def fillings(rr, cc):
    def rec(i, c, rows):
        if i == 5:
            if not any(c):
                yield rows
            return
        allowed = sum(bit[j] for j in range(5) if c[j])
        forced = sum(bit[j] for j in range(5) if c[j] == 5-i)
        for m in row_choices[rr[i]]:
            if m & ~allowed or forced & ~m:
                continue
            yield from rec(i+1, tuple(v-((m >> j) & 1) for j, v in enumerate(c)),
                           rows + (m,))
    yield from rec(0, cc, ())

def forest(h):
    parent = list(range(10))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i, row in enumerate(h):
        for j in indices(row):
            a, b = root(i), root(5+j)
            if a == b:
                return False
            parent[a] = b
    return True

@lru_cache(None)
def counts(r, c):
    z = list(fillings(r, c))
    return len(z), sum(map(forest, z))

# Eight samples per completion-count stratum. The signature is invariant even
# under exchanging the parts or reversing every arc and exchanging the types.
templates, sigs, buckets = [], set(), [0]*4
for trial in range(1, 200001):
    a, b, c, d = aa(), transpose(aa(), 5), aa(), transpose(aa(), 5)
    m, n = margins(a, b), margins(c, d)
    r, s, t, u = (tuple(sorted(v)) for v in (*m, *n))
    sig = tuple(sorted((r, s, t, u)))
    if sig in sigs:
        continue
    l, lf = counts(r, s)
    h, hf = counts(t, u)
    size = l*h
    if not lf*hf or size > 4096:
        continue
    bucket = sum(size > cutoff for cutoff in (128, 512, 1536))
    if buckets[bucket] == 8:
        continue
    sigs.add(sig)
    buckets[bucket] += 1
    templates.append((a,b,c,d,m,n,size,lf*hf))
    if len(templates) == 32:
        break
assert buckets == [8]*4, buckets
print("seed, draws, degree-feasible pairs, forest pairs:",
      261014979, trial, sum(z[-2] for z in templates), sum(z[-1] for z in templates),
      flush=True)

# Exact perfect-matching lookup on all 2^16 labelled 4-by-4 middle graphs.
pm = bytearray(65536)
for p in permutations(range(4)):
    matching = sum(bit[4*i+j] for i,j in enumerate(p))
    free = 65535 ^ matching
    z = free
    while True:
        pm[matching | z] = 1
        if not z:
            break
        z = (z-1) & free

@lru_cache(None)
def compress(v):
    pos = tuple(indices(v))
    assert len(pos) == 4
    return bytes(sum(bit[j] for j,k in enumerate(pos) if w & bit[k])
                 for w in range(1024))

def padded_indices(rows):
    out = []
    for m in rows:
        p = tuple(indices(m))
        assert len(p) in (4,5)
        out.append(p if len(p) == 5 else p+(p[0],))
    return tuple(out)

def variants(a, b, margins_, offset):
    other = 10-offset
    for h in fillings(*margins_):
        if not forest(h):
            continue
        rows = (tuple(v | (bit[5+i] if i < 2 else 0) for i,v in enumerate(a))
                + tuple(v | (w << 5) for v,w in zip(h,b)))
        cols = transpose(rows,10)
        assert [v.bit_count() for v in rows] == [4]*5+[5]*5
        assert [v.bit_count() for v in cols] == [5]*5+[4]*5
        tests = []
        for i, m in enumerate(h, 5):
            for j in indices(m):
                left = tuple(indices(rows[i] ^ bit[j]))
                right = cols[j] ^ bit[i]
                tests.append((offset+i, other+j, *left, compress(right)))
        assert len(tests) == 7
        out = tuple(v << other for v in rows)
        inc = tuple(v << offset for v in cols)
        yield rows, out, inc, padded_indices(out), padded_indices(inc), tests

def short_failures(tests, opposite, acc):
    for x,y,a,b,c,d,tab in tests:
        key = (tab[opposite[a]] | (tab[opposite[b]] << 4)
               | (tab[opposite[c]] << 8) | (tab[opposite[d]] << 12))
        if not pm[key]:
            acc.append((x,y))

# All 1,351 deletion tests in parallel: one bit per deletion set.
N = 20
sets = [sum(bit[i] for i in ss) for k in range(4) for ss in combinations(range(N), k)]
assert len(sets) == 1351
all_tests = (1 << len(sets))-1
alive = [sum(1 << j for j,s in enumerate(sets) if not s & bit[i]) for i in range(N)]
roots = []
unused = all_tests
for v in alive:
    roots.append(unused & v)
    unused &= ~v
assert not unused

def connectivity(pred, succ):
    good = all_tests
    for neighbors in (pred, succ):
        reached = roots.copy()
        changed = True
        while changed:
            changed = False
            for i,(a,b,c,d,e) in enumerate(neighbors):
                old = reached[i]
                if old == alive[i]:
                    continue
                new = old | ((reached[a] | reached[b] | reached[c] |
                              reached[d] | reached[e]) & alive[i])
                if new != old:
                    reached[i] = new
                    changed = True
        for i in range(N):
            good &= ~(alive[i] ^ reached[i])
    return good

def four_paths(g, rev, split, x, y):
    # Unit-capacity vertex splits. Unit transport capacities also suffice:
    # in D-e two internally disjoint x-y paths cannot share a transport arc.
    adj = split.copy()
    src = N+x
    adj[src] ^= bit[y]
    available = rev[y] ^ bit[x]
    value = 0
    for a in indices(g[x] ^ bit[y]):
        opts = g[a] & available
        if not opts:
            continue
        low = opts & -opts
        available ^= low
        b = low.bit_length()-1
        path = (src, a, N+a, b, N+b, y)
        for i,j in zip(path,path[1:]):
            adj[i] ^= bit[j]
            adj[j] |= bit[i]
        value += 1
    while value < 4:
        queue, seen, parent = [src], bit[src], [-1]*(2*N)
        for i in queue:
            nxt = adj[i] & ~seen
            if nxt & bit[y]:
                parent[y] = i
                break
            seen |= nxt
            while nxt:
                low = nxt & -nxt
                j = low.bit_length()-1
                parent[j] = i
                queue.append(j)
                nxt ^= low
        else:
            return False
        j = y
        while j != src:
            i = parent[j]
            adj[i] ^= bit[j]
            adj[j] |= bit[i]
            j = i
        value += 1
    return True

strong_hist, nonstrong_hist = Counter(), Counter()
passed_by_template = []
best, best_key = None, (-1,-1)
for ti,(a,b,c,d,m,n,total,nforest) in enumerate(templates):
    ps, qs = list(variants(a,b,m,0)), list(variants(c,d,n,10))
    assert len(ps)*len(qs) == nforest
    strong_here = 0
    for p in ps:
        for q in qs:
            g, rev = p[1]+q[1], q[2]+p[2]
            good = connectivity(q[4]+p[4], p[3]+q[3])
            failures = []
            short_failures(p[5], q[0], failures)
            short_failures(q[5], p[0], failures)
            split = bit[N:2*N]+list(g)
            cuts = tuple((x,y) for x,y in failures if not four_paths(g,rev,split,x,y))
            key = len(cuts), len(failures)
            if good == all_tests:
                strong_here += 1
                strong_hist[key[::-1]] += 1
                if key > best_key:
                    best_key = key
                    best = (ti, p[0], q[0], g, cuts, tuple(failures), good)
            else:
                nonstrong_hist[key[::-1]] += 1
    passed_by_template.append((total,nforest,strong_here))
print("per template (degree feasible, acyclic, strongly 4-connected):", passed_by_template)
print("strong joint histogram (no four short paths, actual separator):",
      sorted(strong_hist.items()))
print("not strong joint histogram (same local tests, not criticality):",
      sorted(nonstrong_hist.items()))
print("hits:", sum(v for (s,c),v in strong_hist.items() if c == 14))

if best:
    ti,p,q,g,cuts,failures,good = best
    print("best template (zero-based), P->Q and Q->P row masks:",ti,p,q)
    print("best short failures:", failures, "actual cuts:", cuts)
    full = (1 << N)-1
    def reach(rows,x,s):
        seen = frontier = bit[x]
        while frontier:
            nxt = 0
            for i in indices(frontier):
                nxt |= rows[i]
            frontier = nxt & ~(s | seen)
            seen |= frontier
        return seen
    rev = transpose(g,N)
    literal = 0
    for j,s in enumerate(sets):
        remaining = full ^ s
        root = (remaining & -remaining).bit_length()-1
        if reach(g,root,s) == reach(rev,root,s) == remaining:
            literal |= 1 << j
    assert literal == good == all_tests
    print("connectivity passes by deletion size:", [1,20,190,1140])
    def witness(x,y):
        rows = list(g)
        rows[x] ^= bit[y]
        for s in sets:
            if s & (bit[x] | bit[y]):
                continue
            side = reach(rows,x,s)
            if side & bit[y]:
                continue
            outside = full & ~(s | side)
            assert [(i,j) for i in indices(side) for j in indices(g[i] & outside)] == [(x,y)]
            return tuple(indices(s)), tuple(indices(side))
        return None
    arcs = [(x,y) for x in range(N) for y in indices(g[x])]
    heavy = [(x,y) for x,y in arcs if g[x].bit_count()==5 and rev[y].bit_count()==5]
    witnesses = {e:witness(*e) for e in heavy}
    assert {e for e,w in witnesses.items() if w is not None} == set(cuts)
    print("heavy sole exits (arc: (S,X)):", {e:w for e,w in witnesses.items() if w is not None})
    if len(cuts) == 14:
        print("degree pairs (out,in):", [(g[i].bit_count(),rev[i].bit_count()) for i in range(N)])
        print("all deletion outcomes, bit j = pass, size then lexicographic order:", hex(literal))
        certs = [(e,witness(*e)) for e in arcs]
        assert len(certs)==90 and all(w is not None for _,w in certs)
        print("all sole exits (arc,(S,X)):",certs)
    else:
        import networkx as nx
        x,y = next(e for e in (*failures,*heavy) if e not in cuts)
        graph = nx.DiGraph()
        graph.add_nodes_from(range(N))
        graph.add_edges_from(e for e in arcs if e != (x,y))
        paths = list(nx.node_disjoint_paths(graph,x,y))
        interiors = [v for path in paths for v in path[1:-1]]
        assert len(paths)==4 and len(interiors)==len(set(interiors))
        print("nonminimality certificate, deleted arc and four replacements:", (x,y), paths)
```
