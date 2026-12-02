```python
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb, factorial, prod
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
rings = [tuple(range(a, b)) for a, b in [(0, 5), (5, 10), (10, 15), (15, 24)]]
F = {tuple(sorted((v, r[i-1]))) for r in rings for i, v in enumerate(r)}
E = sorted(set(combinations(range(24), 2)) - F)
eid = {e: i for i, e in enumerate(E)}
bits = lambda vs: sum(1 << v for v in vs)
fm = [bits(e) for e in F]
em = [bits(e) for e in E]
assert len(F) == 24 and len(E) == 252

def blocking_clause(B):
    occupied = 0
    for m in fm:
        if (B & m) in (0, m):
            assert not (occupied & m)
            occupied |= m
    return [i for i, m in enumerate(em) if occupied & m and (B & m) in (0, m)]

pools = []
for r in rings:
    local = []
    for w in range(1 << len(r)):
        if sum(((w >> i) ^ (w >> ((i-1) % len(r)))) & 1
               for i in range(len(r))) == len(r)-1:
            local.append(bits(v for i, v in enumerate(r) if w >> i & 1))
    pools.append(local)

# bad[e] is the bitset of required clauses satisfied by setting edge variable e.
bad = [0] * len(E)
nw = 0
for parts in product(*pools):
    B = sum(parts)
    if B & 1 and 11 <= B.bit_count() <= 13:
        for i in blocking_clause(B):
            bad[i] |= 1 << nw
        nw += 1
assert nw == 7875
ALL = (1 << nw) - 1

# Local word: each vertex records its matching partner's ring, or 4+j
# for a chord to local vertex j. Independent dihedral actions preserve validity.
def profiles(c):
    r = rings[c]
    n = len(r)
    actions = [tuple((a+s*i) % n for i in range(n))
               for a in range(n) for s in (-1, 1)]
    seen, groups, w = set(), {}, [-1]*n
    def visit(i):
        while i < n and w[i] != -1:
            i += 1
        if i == n:
            if tuple(w) in seen:
                return
            orbit = set()
            for p in actions:
                t = [0]*n
                for j, x in enumerate(w):
                    t[p[j]] = x if x < 4 else 4+p[x-4]
                orbit.add(tuple(t))
            seen.update(orbit)
            masks = tuple(bits(j for j, x in enumerate(w) if x == d)
                          for d in range(4))
            chords = tuple(eid[(r[j], r[x-4])] for j, x in enumerate(w)
                           if x >= 4 and j < x-4)
            killed = 0
            for e in chords:
                killed |= bad[e]
            key = tuple(m.bit_count() for m in masks)
            groups.setdefault(key, []).append((masks, chords, killed, len(orbit)))
            return
        for d in range(4):
            if d != c:
                w[i] = d
                visit(i+1)
        for j in range(i+2, n):
            if w[j] == -1 and j-i != n-1:
                w[i], w[j] = 4+j, 4+i
                visit(i+1)
                w[j] = -1
        w[i] = -1
    visit(0)
    return groups

P = [profiles(i) for i in range(4)]
pairs = list(combinations(range(4), 2))
relabels = [p+(3,) for p in permutations(range(3))]
cases = []
for a, b, c in product(*[list(p) for p in P[:3]]):
    if (a[1], a[2], b[2]) != (b[0], c[0], c[1]):
        continue
    d = (a[3], b[3], c[3], 0)
    if d not in P[3]:
        continue
    K = (a, b, c, d)
    orbit = {tuple(tuple(K[i][j] for j in p) for i in p) for p in relabels}
    if K == min(orbit):
        cases.append((K, len(orbit)))

@lru_cache(None)
def domain(i, j, a, b):
    rows = tuple(tuple(eid[(u, v)] for y, v in enumerate(rings[j]) if b >> y & 1)
                 for x, u in enumerate(rings[i]) if a >> x & 1)
    cover = 0
    for row in rows:
        for e in row:
            cover |= bad[e]
    return cover, rows

@lru_cache(1024)
def choices(rows):
    out = []
    for p in permutations(range(len(rows))):
        edges = tuple(row[j] for row, j in zip(rows, p))
        cover = 0
        for e in edges:
            cover |= bad[e]
        out.append((cover, edges))
    return out

vp = IDPool(start_from=25)
xs = list(range(1, 25))
size = (CardEnc.atleast(xs, bound=11, vpool=vp).clauses +
        CardEnc.atmost(xs, bound=13, vpool=vp).clauses)
learned = []
solver_calls = 0

def unrestricted(ids):
    global solver_calls
    m = bits(ids)
    if any(not (m & clause) for clause in learned):
        return
    solver_calls += 1
    matching = [E[e] for e in ids]
    assert len(ids) == 12 and len({v for e in matching for v in e}) == 24
    adj = [set() for _ in xs]
    for u, v in F.union(matching):
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(s) == 3 for s in adj)
    with Solver(name="g4", bootstrap_with=size) as s:
        for v, ns in enumerate(adj):
            for u, w in combinations(ns, 2):
                t = [u+1, v+1, w+1]
                s.add_clause(t)
                s.add_clause([-x for x in t])
        if s.solve():
            model = set(s.get_model())
            B = bits(v for v in range(24) if v+1 in model)
            assert 11 <= B.bit_count() <= 13
            assert all(sum(((B >> v) & 1) == ((B >> u) & 1) for u in ns) <= 1
                       for v, ns in enumerate(adj))
            clause = bits(blocking_clause(B))
            assert not (clause & m)
            learned.append(clause)
            return
    print("Unrestricted SAT returned UNSAT. Matching:", sorted(matching), flush=True)
    neighborhoods = [bits(ns) for ns in adj]
    for k in (11, 12):
        tested = valid = 0
        B = (1 << k)-1
        while B < (1 << 24):
            tested += 1
            if all((n & (B if B >> v & 1 else ~B)).bit_count() <= 1
                   for v, n in enumerate(neighborhoods)):
                valid += 1
            low = B & -B
            h = B + low
            B = h | (((B ^ h) >> 2) // low)
        print("black size, tested sets, valid sets:", k, tested, valid, flush=True)
        assert tested == comb(24, k) and valid == 0
    raise SystemExit

def search_cells(cells, fixed, killed, weight):
    cells.sort(key=lambda x: len(x[1]))
    suffix = [0]*(len(cells)+1)
    for i in reversed(range(len(cells))):
        suffix[i] = suffix[i+1] | cells[i][0]
    def branch(i, hit, edges):
        if (hit | suffix[i]) != ALL:
            return 0
        if i == len(cells):
            unrestricted(edges)
            return weight
        return sum(branch(i+1, hit | h, edges+es) for h, es in choices(cells[i][1]))
    return branch(0, killed, fixed)

# Independent total by inclusion-exclusion on subsets of forbidden cycle edges.
poly = [1]
for r in rings:
    n = len(r)
    q = [n*comb(n-k, k)//(n-k) for k in range(n//2+1)]
    z = [0]*(len(poly)+len(q)-1)
    for i, x in enumerate(poly):
        for j, y in enumerate(q):
            z[i+j] += x*y
    poly = z
expected = sum((-1)**k*x*prod(range(1, 24-2*k, 2)) for k, x in enumerate(poly))
print("witnesses, count-matrix orbits, labeled completions:", nw, len(cases), expected,
      flush=True)

labeled = survivors = 0
last = monotonic()
for case, (K, matrix_weight) in enumerate(cases, 1):
    active = [(i, j) for i, j in pairs if K[i][j]]
    mult = prod(factorial(K[i][j]) for i, j in active)
    for rec in product(*(P[i][K[i]] for i in range(4))):
        weight = matrix_weight*prod(r[3] for r in rec)
        labeled += weight*mult
        hit = rec[0][2] | rec[1][2] | rec[2][2] | rec[3][2]
        cells = [domain(i, j, rec[i][0][j], rec[j][0][i]) for i, j in active]
        possible = hit
        for h, _ in cells:
            possible |= h
        if possible == ALL:
            fixed = tuple(e for r in rec for e in r[1])
            survivors += search_cells(cells, fixed, hit, weight)
    if monotonic()-last > 40:
        print("completed matrices, labeled, restricted survivors:", case, labeled,
              survivors, flush=True)
        last = monotonic()

assert labeled == expected
print("EXCLUDED. Labeled completions:", labeled,
      "blocking all 7875 witnesses:", survivors,
      "unrestricted coloring clauses learned:", len(learned),
      "seconds:", round(monotonic()-start, 2))
```
