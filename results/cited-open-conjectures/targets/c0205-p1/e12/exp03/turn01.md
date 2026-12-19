```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

n, k = 16, 4
R = range(n)
full = (1 << n) - 1
def mask(xs):
    return sum(1 << x for x in xs)

# Normalize the matching to the diagonal. Rows 0..7 and columns 8..15
# have degree five. Column c is 0; the planted rows are 0,8,9,10.
x, c = 0, 0
us = (8, 9, 10)
P = mask((0, 8, 9, 10, 11))
plant = {x: P, **{u: P | (1 << h) for h, u in enumerate(us, 1)}}

# Exhaust every possible support of c and every U in which u alone hits c.
# The other matrix entries are unrestricted in this exclusion.
counts = Counter()
for extra in combinations(sorted(set(R) - set(plant)), 2):
    support = mask((*plant, *extra))
    free = full ^ support
    for u in us:
        assert plant[x] & ~plant[u] == 0
        T = free
        while True:
            U = T | (1 << u)
            V = U | (1 << x)
            assert U & support == 1 << u
            assert V.bit_count() <= n - k
            # N(V)=N(U) in EVERY completion, because N(x) is in N(u).
            tight_size = U.bit_count() + k
            counts[u, "tested"] += 1
            counts[u, "compatible"] += int(tight_size >= V.bit_count() + k)
            if T == 0:
                break
            T = (T - 1) & free
print("c-edge witness tests (u, tested, compatible):",
      [(u, counts[u, "tested"], counts[u, "compatible"]) for u in us], flush=True)

def var(r, j):
    return 1 + n*r + j

def hall(rows):
    N = [0] * (1 << n)
    bad, tight = [], []
    for U in range(1, 1 << n):
        b = U & -U
        N[U] = N[U ^ b] | rows[b.bit_length()-1]
        if U.bit_count() > n-k:
            continue
        slack = N[U].bit_count() - U.bit_count() - k
        if slack < 0:
            bad.append((U, full ^ N[U]))
            if len(bad) == 32:
                break
        elif slack == 0:
            tight.append(U)
    marked = [0]*n
    if not bad:
        for U in tight:
            T = U
            while T:
                b = T & -T
                marked[b.bit_length()-1] |= N[U] & ~N[U ^ b]
                T ^= b
    return bad, marked

# Seek one connected control in each shard, retaining the 15-edge heavy
# tree but relaxing criticality. The universal exclusion above does not
# depend on finding either control or on these choices of low-low edges.
def control(shard):
    F = {(0,j) for j in (8,9,10,11)} | {(1,8 if shard else 12), (2,13), (3,14)}
    pool = IDPool(start_from=257)
    with Solver(name="g4") as s:
        for r in R:
            s.add_clause([var(r,r)])
            s.append_formula(CardEnc.equals([var(r,j) for j in R],
                                  bound=5+(r>=8), vpool=pool).clauses)
        for j in R:
            s.append_formula(CardEnc.equals([var(r,j) for r in R],
                                  bound=5+(j<8), vpool=pool).clauses)
        for r in plant:
            for j in R:
                s.add_clause([var(r,j) if plant[r] & (1<<j) else -var(r,j)])
        for r in range(8):
            for j in range(8,16):
                s.add_clause([var(r,j) if (r,j) in F else -var(r,j)])
        for _ in range(300):
            if not s.solve():
                return None, "fixed control placement UNSAT"
            pos = set(v for v in s.get_model() if v > 0)
            rows = [mask(j for j in R if var(r,j) in pos) for r in R]
            H = nx.Graph()
            H.add_nodes_from(R)
            H.add_edges_from((r,j) for r in range(8,16) for j in range(8)
                             if var(r,j) in pos)
            assert H.number_of_edges() == 15
            if not nx.is_connected(H):
                for C in nx.connected_components(H):
                    s.add_clause([var(r,j) for r in range(8,16) for j in range(8)
                                  if (r in C) != (j in C)])
                continue
            bad, marked = hall(rows)
            if not bad:
                return rows, marked
            for U, missing in bad:
                s.add_clause([var(r,j) for r in R if U & (1<<r)
                              for j in R if missing & (1<<j)])
    return None, "control iteration limit"

deletions = [mask(S) for t in range(k) for S in combinations(R,t)]
assert len(deletions) == 697
def deletion_checks(adj):
    rev = [mask(r for r in R if adj[r] & (1<<j)) for j in R]
    passed, first_cut = 0, None
    for S in deletions:
        alive = full ^ S
        for direction in (adj, rev):
            todo = seen = alive & -alive
            while todo:
                b = todo & -todo
                new = direction[b.bit_length()-1] & alive & ~seen
                todo = (todo ^ b) | new
                seen |= new
            if seen != alive:
                break
        else:
            passed += 1
            continue
        if first_cut is None:
            first_cut = tuple(r for r in R if S & (1<<r))
    return passed, first_cut

for shard in (0,1):
    rows, marked = control(shard)
    if rows is None:
        print("shard", shard, marked, flush=True)
        continue
    adj = [m ^ (1<<r) for r,m in enumerate(rows)]
    assert deletion_checks(adj) == (697,None)
    checks = {}
    for r in R:
        for j in R:
            if adj[r] & (1<<j):
                reduced = adj.copy()
                reduced[r] ^= 1<<j
                checks[r,j] = deletion_checks(reduced)
                assert (checks[r,j][0] < 697) == bool(marked[r] & (1<<j))
    heavy = [(r,j) for r,j in checks if r>=8 and j<8]
    print("shard", shard, "outgoing masks", adj, "base 697/697",
          "critical arcs", sum(v[0]<697 for v in checks.values()), "/", len(checks),
          "critical heavy", sum(checks[e][0]<697 for e in heavy), "/", len(heavy))
    print("after single arc deletion (passed, first cut):",
          {e:checks[e] for h,u in enumerate(us,1) for e in [(u,c),(u,h)]},
          flush=True)
```
