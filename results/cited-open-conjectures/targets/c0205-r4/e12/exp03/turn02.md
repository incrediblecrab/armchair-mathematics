```python
from itertools import combinations
from collections import Counter
import numpy as np

# Repeat without using any heavy-forest theorem or cycle sieve.
V = range(17)
ALL = (1 << 17) - 1
exc = 5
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
ix = {a:e for e,a in enumerate(A)}
H = [sum(1 << v for u,v in A if u == t) for t in V]
deg = [h.bit_count() for h in H]
assert len(A) == 90 and Counter(deg) == {5:12,6:5}
FULL = (1 << 90)-1
EVEN = sum(1 << e for e in range(0,90,2))
S3 = [sum(1 << v for v in s) for s in combinations(V,3)]
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

# Exactly index all potentially empty or sole-crossing cuts, over all 680
# triples. A discarded cut has >=2 crossings from the row bound or the
# column bound alone, for every completion of minimum semidegree four.
z = np.arange(1 << 17, dtype=np.int32)
pc = np.fromiter((i.bit_count() for i in range(1 << 17)), dtype=np.int16)
lb = [np.maximum(0, pc[z & H[u]] - (deg[u]-4)).astype(np.uint8) for u in V]
compact = np.arange(1 << 14, dtype=np.int32)
cross = [0]*90
nc = 0
for s in S3:
    x = compact
    for v in bits(s):
        x = (x & ((1 << v)-1)) | ((x >> v) << (v+1))
    y = x[::-1]
    b = np.zeros(len(x), dtype=np.uint8)
    for u in bits(ALL ^ s):
        b += ((x >> u) & 1).astype(np.uint8) * lb[u][y]
    good = b <= 1
    good[0] = good[-1] = False
    for t in np.flatnonzero(good & good[::-1]):
        X,Y = int(x[t]),int(y[t])
        bit = 1 << nc
        nc += 1
        for u in bits(X):
            for v in bits(H[u] & Y):
                cross[ix[u,v]] |= bit
assert len(S3) == 680 and nc == 6240
ALLCUT = (1 << nc)-1
tabs = []
for k in range(0,90,8):
    tab = [(0,0)]
    for c in cross[k:k+8]:
        tab += [(a|c,b|(a&c)) for a,b in tab]
    tabs.append(tab)
def scan(kept):
    once = twice = 0
    for t in tabs:
        a,b = t[kept & 255]
        twice |= b | (once & a)
        once |= a
        kept >>= 8
    return once == ALLCUT, once ^ twice

# Use only checked host automorphisms fixing the exceptional vertex.
def reflect(u):
    if u >= 15:
        return u
    j,i = divmod(u,5)
    return 5*j+(-i+j-1)%5
def flip(u):
    if u >= 15:
        return 31-u
    j,i = divmod(u,5)
    return 5*(2-j)+(-i)%5
group = {tuple(f(u) for u in V) for f in
         (lambda u:u, reflect, flip, lambda u:reflect(flip(u)))}
assert len(group) == 4
for g in group:
    assert sorted(g) == list(V) and g[exc] == exc
    assert {tuple(sorted((g[u],g[v]))) for u,v in E} == E
    assert all(tuple(g[h[u]] for u in V) in group for h in group)

def flows(ro,ci):
    a0 = sum(1 << v for v in V if ci[v] >= 1)
    b0 = sum(1 << v for v in V if ci[v] >= 2)
    rows = []
    for u in V:
        if ro[u]:
            dom = H[u] & a0
            choices = [(sum(1 << v for v in t),sum(1 << ix[u,v] for v in t))
                       for t in combinations(bits(dom),ro[u])]
            if not choices:
                return
            rows.append((len(choices),u,dom,choices))
    rows.sort()
    L = len(rows)
    s1,s2 = [0]*(L+1),[0]*(L+1)
    for i in reversed(range(L)):
        d = rows[i][2]
        s1[i] = s1[i+1] | d
        s2[i] = s2[i+1] | (s1[i+1] & d)
    def rec(i,a,b,m):
        if a & ~s1[i] or b & ~s2[i]:
            return
        if i == L:
            yield m
            return
        must = (a & ~s1[i+1]) | (b & ~s2[i+1])
        for t,arcs in rows[i][3]:
            if not (t & ~a or must & ~t):
                yield from rec(i+1,a & ~(t & ~b),b & ~t,m|arcs)
    yield from rec(0,a0,b0,0)

seen = set()
reps = 0
assign_with_flow = 0
completed, weak, hist = Counter(), Counter(), Counter()
best = {}
for extra in combinations([u for u in V if u != exc],7):
    P = (exc,)+extra
    pm = sum(1 << u for u in P)
    if pm in seen:
        continue
    orbit = {sum(1 << g[u] for u in P) for g in group}
    assert not (orbit & seen)
    seen.update(orbit)
    w = len(orbit)
    reps += 1
    ro = [deg[u] - (4 if u in P else 5) for u in V]
    ci = [deg[u] - (6 if u == exc else 5 if u in P else 4) for u in V]
    assert sum(ro) == sum(ci) == 13
    heavy = [(1 << e,cross[e]) for e,(u,v) in enumerate(A) if u not in P and v in P]
    had = False
    for omit in flows(ro,ci):
        had = True
        supported = not bool(omit & (omit >> 1) & EVEN)
        completed[supported] += w
        strong,solo = scan(FULL ^ omit)
        if not strong:
            weak[supported] += w
            continue
        # The nonheavy arcs each have a singleton shore witness by degree.
        score = 77-sum(1 for b,c in heavy if not (omit & b or solo & c))
        hist[supported,score] += w
        if supported not in best or score > best[supported][0]:
            best[supported] = (score,tuple(sorted(P)),omit)
    if had:
        assign_with_flow += w
    if reps % 500 == 0:
        print("progress",reps,len(seen),sum(completed.values()),
              {k:v[0] for k,v in best.items()},flush=True)

assert len(seen) == 11440
assert sum(completed.values()) == sum(weak.values())+sum(hist.values())
print("assignments, representatives, assignments with flow",len(seen),reps,assign_with_flow)
print("degree completions by full host support",sorted(completed.items()))
print("not strongly 4-connected by full host support",sorted(weak.items()))
print("(full host support, number of critical arcs): multiplicity",sorted(hist.items()))
print("counterexamples",sum(c for (_,score),c in hist.items() if score == 77),flush=True)

# Definition-level replay, independent of the cut tables.
def replay(arcs):
    out = [sum(1 << v for u,v in arcs if u == t) for t in V]
    inc = [sum(1 << u for u,v in arcs if v == t) for t in V]
    def reach(u,alive,adj):
        seen = front = 1 << u
        while front:
            nxt = 0
            for t in bits(front):
                nxt |= adj[t]
            front = nxt & alive & ~seen
            seen |= front
        return seen
    wit = {}
    for s in S3:
        alive = ALL ^ s
        r = next(bits(alive))
        assert reach(r,alive,out) == reach(r,alive,inc) == alive
        for u,v in arcs:
            if (s >> u | s >> v) & 1 or (u,v) in wit:
                continue
            out[u] ^= 1 << v
            X = reach(u,alive,out)
            out[u] ^= 1 << v
            if not X >> v & 1:
                Y = alive ^ X
                assert [(a,b) for a,b in arcs if X >> a & 1 and Y >> b & 1] == [(u,v)]
                wit[u,v] = (tuple(bits(s)),tuple(bits(X)))
    return wit
for supported,(score,P,omit) in sorted(best.items()):
    arcs = [a for e,a in enumerate(A) if not omit >> e & 1]
    assert len(arcs) == 77
    assert [sum(a==t for a,b in arcs) for t in V] == [4 if t in P else 5 for t in V]
    assert [sum(b==t for a,b in arcs) for t in V] == [6 if t==exc else 5 if t in P else 4 for t in V]
    wit = replay(arcs)
    assert len(wit) == score
    print("best direct replay: full support",supported,"strong triples",len(S3),
          "critical",len(wit),"P",P,"omissions",[A[e] for e in bits(omit)],
          "dispensable",sorted(set(arcs)-wit.keys()))
    if score == 77:
        print("certificates: arc -> (S,X)",sorted(wit.items()))
```
