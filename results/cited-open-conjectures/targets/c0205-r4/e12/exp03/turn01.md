```python
from itertools import combinations
from collections import Counter
import numpy as np

n = 17
V = range(n)
ALL = (1 << n) - 1
exc = 5  # (j,i) = 5*j+i; caps 15 and 16

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

E = set()
def edge(u, v):
    E.add(tuple(sorted((u, v))))

for j in range(3):
    for i in range(5):
        u = 5*j+i
        edge(u, 5*j+(i+1)%5)
        if j < 2:
            edge(u, u+5)
            edge(u, 5*(j+1)+(i+1)%5)
        if j != 1:
            edge(u, 15 if j == 0 else 16)

A = [a for u,v in sorted(E) for a in ((u,v),(v,u))]
idx = {a:i for i,a in enumerate(A)}
H = [sum(1 << v for u,v in A if u == t) for t in V]
deg = [h.bit_count() for h in H]
assert len(A) == 90 and Counter(deg) == {5:12, 6:5}
FULL = (1 << 90)-1
EVEN = sum(1 << i for i in range(0,90,2))
triples = [sum(1 << v for v in t) for t in combinations(V,3)]
assert len(triples) == 680

# Index every cut that could have zero or one surviving crossing arc.
# For u in X, at most deg[u]-4 arcs can be omitted from u to Y.
# The same bound holds at heads by reversing the cut.
pc = np.fromiter((i.bit_count() for i in range(1 << n)), dtype=np.int16)
z = np.arange(1 << n, dtype=np.int32)
loss = [np.maximum(0, pc[z & H[u]] - (deg[u]-4)).astype(np.uint8) for u in V]
compact = np.arange(1 << 14, dtype=np.int32)
cross = [0]*90
cuts = []
for s in triples:
    x = compact
    for v in bits(s):
        x = (x & ((1 << v)-1)) | ((x >> v) << (v+1))
    y = x[::-1]
    lb = np.zeros(len(x), dtype=np.uint8)
    for u in bits(ALL ^ s):
        lb += ((x >> u) & 1).astype(np.uint8) * loss[u][y]
    good = lb <= 1
    good[0] = good[-1] = False
    for t in np.flatnonzero(good & good[::-1]):
        X, Y = int(x[t]), int(y[t])
        b = 1 << len(cuts)
        cuts.append((s,X))
        for u in bits(X):
            for v in bits(H[u] & Y):
                cross[idx[u,v]] |= b

# Bit i represents cut i. Combine blocks of eight arc directions to
# compute the cuts crossed at least once and at least twice.
tables = []
for start in range(0,90,8):
    tab = [(0,0)]
    for e in range(start,min(90,start+8)):
        c = cross[e]
        tab += [(a|c, b|(a&c)) for a,b in tab]
    tables.append(tab)
allcuts = (1 << len(cuts))-1

def cutscan(d):
    once = twice = 0
    for tab in tables:
        a,b = tab[d & 255]
        twice |= b | (once & a)
        once |= a
        d >>= 8
    return once == allcuts, once ^ twice

def forest(es):
    parent = list(V)
    def root(u):
        while parent[u] != u:
            u = parent[u]
        return u
    for e in es:
        u,v = A[e]
        a,b = root(u),root(v)
        if a == b:
            return False
        parent[a] = b
    return True

# Enumerate integral omission flows once each: choose each nonzero row's
# entire subset; c1,c2 are columns still needing >=1, >=2 omissions.
def flows(ro, ci):
    c1 = sum(1 << v for v in V if ci[v] >= 1)
    c2 = sum(1 << v for v in V if ci[v] >= 2)
    rows = []
    for u in V:
        if ro[u]:
            dom = H[u] & c1
            choices = [(sum(1 << v for v in t),
                        sum(1 << idx[u,v] for v in t))
                       for t in combinations(bits(dom), ro[u])]
            if not choices:
                return
            rows.append((len(choices),u,dom,choices))
    rows.sort()
    L = len(rows)
    suf1, suf2 = [0]*(L+1), [0]*(L+1)
    for i in reversed(range(L)):
        dom = rows[i][2]
        suf1[i] = suf1[i+1] | dom
        suf2[i] = suf2[i+1] | (suf1[i+1] & dom)
    def rec(i,a,b,m):
        if (a & ~suf1[i]) or (b & ~suf2[i]):
            return
        if i == L:
            yield m
            return
        must = (a & ~suf1[i+1]) | (b & ~suf2[i+1])
        for t,arcs in rows[i][3]:
            if not (t & ~a or must & ~t):
                yield from rec(i+1, a & ~(t & ~b), b & ~t, m|arcs)
    yield from rec(0,c1,c2,0)

stats = Counter()
hist = Counter()
best = None
print("host edges", len(E), "triples", len(triples),
      "potential zero/one-crossing ordered cuts", len(cuts), flush=True)

for extra in combinations([u for u in V if u != exc],7):
    P = frozenset((exc,)+extra)
    ro = [deg[u] - (4 if u in P else 5) for u in V]
    ci = [deg[u] - (6 if u == exc else 5 if u in P else 4) for u in V]
    assert sum(ro) == sum(ci) == 13
    heavy = [e for e,(u,v) in enumerate(A) if u not in P and v in P]
    forced = [e for e in heavy if not ro[A[e][0]] or not ci[A[e][1]]]
    stats["assignments"] += 1
    if not forest(forced):
        continue
    stats["forced forest assignments"] += 1
    hm = sum(1 << e for e in heavy)
    cache = {}
    had_flow = had_forest = False
    for omit in flows(ro,ci):
        had_flow = True
        stats["degree completions after forced-cycle sieve"] += 1
        key = hm & omit
        if key not in cache:
            es = [e for e in heavy if not (key >> e & 1)]
            cache[key] = es if forest(es) else None
        es = cache[key]
        if es is None:
            continue
        had_forest = True
        full_support = not bool(omit & (omit >> 1) & EVEN)
        stats["completed forests"] += 1
        stats["completed forests with all 45 edges supported"] += full_support
        strong, solo = cutscan(FULL ^ omit)
        if not strong:
            stats["failed strong connectivity"] += 1
            continue
        # Every nonheavy arc has a singleton shore witness by degree.
        score = 77 - sum(not (solo & cross[e]) for e in es)
        hist[full_support, score] += 1
        if best is None or (score,full_support) > best[:2]:
            best = (score,full_support,P,omit)
    stats["assignments with flows after forced-cycle sieve"] += had_flow
    stats["assignments with completed forests"] += had_forest

assert stats["assignments"] == 11440
print("census", dict(stats))
print("strong completions: (all 45 edges supported, critical arcs) -> count",
      sorted(hist.items()))
print("counterexamples", sum(c for (_,score),c in hist.items() if score == 77))

# Independently replay the best completion directly from the definitions.
if best is not None:
    score,full_support,P,omit = best
    arcs = [a for e,a in enumerate(A) if not (omit >> e & 1)]
    out = [sum(1 << v for u,v in arcs if u == t) for t in V]
    inc = [sum(1 << u for u,v in arcs if v == t) for t in V]
    assert len(arcs) == 77
    assert [a.bit_count() for a in out] == [4 if u in P else 5 for u in V]
    assert [a.bit_count() for a in inc] == [6 if u == exc else 5 if u in P else 4 for u in V]
    def reach(u,alive,adj):
        seen = front = 1 << u
        while front:
            nxt = 0
            for v in bits(front):
                nxt |= adj[v]
            front = nxt & alive & ~seen
            seen |= front
        return seen
    witness = {}
    for s in triples:
        alive = ALL ^ s
        r = next(bits(alive))
        assert reach(r,alive,out) == reach(r,alive,inc) == alive
        for u,v in arcs:
            if (s >> u | s >> v) & 1:
                continue
            out[u] ^= 1 << v
            X = reach(u,alive,out)
            out[u] ^= 1 << v
            if not (X >> v & 1) and (u,v) not in witness:
                Y = alive ^ X
                assert [(a,b) for a,b in arcs if X >> a & 1 and Y >> b & 1] == [(u,v)]
                witness[u,v] = (tuple(bits(s)),tuple(bits(X)))
    assert len(witness) == score
    print("best P", sorted(P), "omitted", [A[e] for e in bits(omit)],
          "supported undirected edges", len({tuple(sorted(a)) for a in arcs}))
    print("direct replay: strong triples", len(triples), "critical", len(witness),
          "dispensable", sorted(set(arcs)-witness.keys()))
    if score == 77:
        print("sole-crossing certificates: arc -> (S, reachable X)", sorted(witness.items()))
```
