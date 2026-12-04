```python
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm
from random import Random
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
def edge(u, v):
    return (u, v) if u < v else (v, u)

# Integer coordinates preserve the icosahedron's edge relation.
points = set()
for a, b in product((-1, 1), repeat=2):
    p = (0, a, 2*b)
    for _ in range(3):
        points.add(p)
        p = p[1:] + p[:1]
points = sorted(points)
old = sorted((i, j) for i, j in combinations(range(12), 2)
             if sum((a-b)**2 for a, b in zip(points[i], points[j])) in (4, 6))
mid = {e: 12+i for i, e in enumerate(old)}
rot = [points.index(p[1:]+p[:1]) for p in points]
rot += [mid[edge(rot[i], rot[j])] for i, j in old]
edges = {edge(v, mid[e]) for e in old for v in e}
for i, j, k in combinations(range(12), 3):
    es = [(i, j), (j, k), (i, k)]
    if all(e in mid for e in es):
        edges.update(edge(a, b) for a, b in combinations([mid[e] for e in es], 2))

def re(e):
    return edge(rot[e[0]], rot[e[1]])
EO = sorted({tuple(sorted((e, re(e), re(re(e))))) for e in edges})
VO = sorted({tuple(sorted((v, rot[v], rot[rot[v]]))) for v in range(42)})
assert (len(old), len(edges), len(EO), len(VO)) == (30, 120, 40, 14)
assert all(len(set(o)) == 3 for o in EO+VO)
assert nx.check_planarity(nx.Graph(sorted(edges)))[0]
orbit = {v: i for i, o in enumerate(VO) for v in o}
vbits = [sum(1 << v for v in o) for o in VO]
host = [dict() for _ in range(42)]
for i, o in enumerate(EO):
    for u, v in o:
        host[u][v] = host[v][u] = 1 << i

# Store one explicit simple 9-cycle for each distinct orbit seed.
seeds = {}
def walk(s, path, used, mask):
    v = path[-1]
    if len(path) == 9:
        if path[1] < v and s in host[v]:
            seeds.setdefault(mask | host[v][s], path)
        return
    for u, b in host[v].items():
        if u > s and not (used >> u & 1):
            walk(s, path+(u,), used | (1 << u), mask | b)
for s in range(42):
    walk(s, (s,), 1 << s, 0)
seed_masks = sorted(seeds)
assert seed_masks
print("distinct 9-cycle seed masks:", len(seeds), flush=True)

def adjacency(mask):
    return [[u for u, b in host[v].items() if mask & b] for v in range(42)]

@lru_cache(maxsize=16384)
def short_odd(mask):
    adj = adjacency(mask)
    for o in VO:
        s = 2*o[0]
        dist = [-1]*84
        dist[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            if dist[x] == 7:
                break
            for u in adj[x//2]:
                y = 2*u + 1-(x & 1)
                if y == s+1:
                    return True
                if dist[y] < 0:
                    dist[y] = dist[x]+1
                    q.append(y)
    return False

def girth(adj):
    best = 43
    for s in range(42):
        d, parent = [-1]*42, [-1]*42
        d[s] = 0
        q = deque([s])
        while q:
            v = q.popleft()
            for u in adj[v]:
                if d[u] < 0:
                    parent[u], d[u] = v, d[v]+1
                    q.append(u)
                elif parent[v] != u and parent[u] != v:
                    best = min(best, d[v]+d[u]+1)
    return best

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits ^= b

def mwis_oracle(adj):
    # Compile deletion/inclusion and disconnected-component recurrences once.
    nodes = []
    @lru_cache(None)
    def build(S):
        if not S:
            return 0
        front = comp = S & -S
        while front:
            b = front & -front
            new = adj[b.bit_length()-1] & S & ~comp
            comp |= new
            front = (front ^ b) | new
        if comp != S:
            node = (-1, build(comp), build(S ^ comp))
        else:
            v = max(indices(S), key=lambda x: (S & adj[x]).bit_count())
            rest = S ^ (1 << v)
            node = (v, build(rest & ~adj[v]), build(rest))
        nodes.append(node)
        return len(nodes)
    root = build((1 << 42)-1)
    build.cache_clear()
    def solve(w):
        vals, sets = [0], [0]
        for v, a, b in nodes:
            if v < 0:
                vals.append(vals[a]+vals[b])
                sets.append(sets[a] | sets[b])
            elif w[orbit[v]] + vals[a] >= vals[b]:
                vals.append(w[orbit[v]] + vals[a])
                sets.append((1 << v) | sets[a])
            else:
                vals.append(vals[b])
                sets.append(sets[b])
        return vals[root], sets[root]
    return solve

def integers(xs):
    fs = [Fraction(float(x)).limit_denominator(100000) for x in xs]
    d = lcm(*(x.denominator for x in fs))
    return [x.numerator*(d//x.denominator) for x in fs], d

def optimize(mask, neighbors):
    adj = [sum(1 << u for u in ns) for ns in neighbors]
    mwis = mwis_oracle(adj)
    alpha, _ = mwis([1]*14)
    rows = {}
    def add(S):
        assert all(not (adj[v] & S) for v in indices(S))
        h = tuple((S & o).bit_count() for o in vbits)
        rows.setdefault(h, S)
    for o in VO:
        add(1 << o[0])
    rng = Random(mask)
    order = list(range(42))
    for _ in range(64):
        rng.shuffle(order)
        S = 0
        for v in order:
            if not (adj[v] & S):
                S |= 1 << v
        add(S)
    rounds = 0
    while True:
        rounds += 1
        H = list(rows)
        lp = linprog([-3]*14, A_ub=np.asarray(H), b_ub=np.ones(len(H)),
                     method="highs-ds",
                     options={"dual_feasibility_tolerance": 1e-9,
                              "primal_feasibility_tolerance": 1e-9})
        assert lp.success, lp.message
        w, D = integers(lp.x)
        assert min(w) >= 0
        assert all(sum(x*y for x, y in zip(h, w)) <= D for h in H)
        A, I = mwis(w)
        if A > D:
            # Extend a maximizing set to maximality without losing weight.
            for v in range(42):
                if not (adj[v] & I):
                    I |= 1 << v
            n = len(rows)
            add(I)
            assert len(rows) == n+1
            continue
        # The floating LP only proposed certificates. Check optimality over Z.
        p, L = integers(-lp.ineqlin.marginals)
        assert A == D and min(p) >= 0
        assert all(sum(t*h[i] for t, h in zip(p, H)) >= 3*L for i in range(14))
        assert D*sum(p) == 3*sum(w)*L
        support = [(rows[h], t) for t, h in zip(p, H) if t]
        g = gcd(3*L, *(t for _, t in support))
        coloring = (3*sum(p)//g, 3*L//g,
                    [(hex(S), t//g) for S, t in support])
        return Fraction(3*sum(w), A), alpha, rounds, (w, A, hex(I), coloring)

rng = Random(260307)
seen = set()
hist, ghist, ehist, ahist = Counter(), Counter(), Counter(), Counter()
tries = rejected = no_even = duplicates = rounds_total = 0
best = None
best_cert = None
while sum(hist.values()) < 96 and monotonic()-start < 235:
    tries += 1
    seed = rng.choice(seed_masks)
    if short_odd(seed):
        rejected += 1
        continue
    mask = seed
    order = list(range(40))
    rng.shuffle(order)
    for i in order:
        bit = 1 << i
        if not mask & bit and not short_odd(mask | bit):
            mask |= bit
    if mask in seen:
        duplicates += 1
        continue
    seen.add(mask)
    adj = adjacency(mask)
    g = girth(adj)
    if g not in (4, 6, 8):
        assert g == 9
        no_even += 1
        continue
    assert not short_odd(mask)
    assert all(short_odd(mask | (1 << i)) for i in range(40) if not mask >> i & 1)
    value, alpha, rounds, cert = optimize(mask, adj)
    m = 3*mask.bit_count()
    hist[str(value)] += 1
    ghist[g] += 1
    ehist[m] += 1
    ahist[alpha] += 1
    rounds_total += rounds
    key = (value, m, -mask)
    if best is None or key > best:
        best = key
        best_cert = (hex(mask), seeds[seed], g, m, alpha, str(value), cert)
    if sum(hist.values()) % 24 == 0:
        print("checked", sum(hist.values()), "exact optima", dict(hist),
              "elapsed", round(monotonic()-start, 1), flush=True)
    if value > Fraction(7, 3):
        break
print("attempts, rejected seeds, no short even cycle, duplicate masks:",
      tries, rejected, no_even, duplicates)
print("optima:", sorted(hist.items(), key=lambda p: Fraction(p[0])))
print("ordinary girths:", sorted(ghist.items()), "edge counts:", sorted(ehist.items()))
print("independence numbers:", sorted(ahist.items()), "total master LPs:", rounds_total)
print("best (mask, 9-cycle, girth, edges, alpha, chi_f, "
      "(orbit weights, A, max independent set, (a,b,independent sets with multiplicities per rotation))):")
print(best_cert)
```
