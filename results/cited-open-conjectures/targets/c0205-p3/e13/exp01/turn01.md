```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

V = range(15)
ALL = (1 << 15) - 1
X, Y, Z = tuple(range(7)), tuple(range(7, 14)), 14
bit = lambda i: 1 << i
pc = int.bit_count

def members(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(vs):
    return sum(bit(v) for v in vs)

# Canonical colored tree code, preserving shores and both marks.
def treecode(g, centers, colors, marks):
    def rooted(v, p):
        return (colors[v], int(v in marks),
                tuple(sorted(rooted(w, v) for w in g[v] if w != p)))
    if len(centers) == 1:
        return (1, rooted(centers[0], -1))
    u, v = centers
    return (2, tuple(sorted((rooted(u, v), rooted(v, u)))))

# A t-vertex component has 10t-11(t-1)=11-t unused zeros.
# The total is 17. Two isolates cost 20; one plus four leaves costs 18.
# Thus there are three nontrivial trees, each with t+2*leaves <= 11.
types = []
for t in range(2, 8):
    for g0 in nx.nonisomorphic_trees(t):
        leaves = sum(d == 1 for _, d in g0.degree())
        if t + 2 * leaves > 11:
            continue
        centers = tuple(nx.center(g0))
        c = nx.bipartite.color(g0)
        seen = set()
        for flip in (0, 1):
            colors = {v: c[v] ^ flip for v in g0}
            key = treecode(g0, centers, colors, ())
            if key not in seen:
                seen.add(key)
                types.append((g0, centers, colors, sum(x == 0 for x in colors.values())))

def prefixes():
    for ids in combinations_with_replacement(range(len(types)), 3):
        ts = [types[i] for i in ids]
        if sum(len(g) for g, _, _, _ in ts) != 16 or sum(t[3] for t in ts) != 8:
            continue
        gs, centers, colors, off = [], [], {}, 0
        for g, cs, co, _ in ts:
            rel = {v: off + i for i, v in enumerate(g)}
            gs.append(nx.relabel_nodes(g, rel))
            centers.append(tuple(rel[v] for v in cs))
            colors.update({rel[v]: co[v] for v in g})
            off += len(g)
        rows = [v for v in colors if colors[v] == 0]
        cols = [v for v in colors if colors[v] == 1]
        edges, caps = [], []
        for g in gs:
            for a, b in g.edges():
                u, v = (a, b) if colors[a] == 0 else (b, a)
                edges.append((u, v))
                def sidecap(start, stop):
                    stack, side = [start], {start, stop}
                    n = leaves = 0
                    while stack:
                        w = stack.pop()
                        n += 1
                        leaves += g.degree(w) == 1
                        for h in g[w]:
                            if h not in side:
                                side.add(h)
                                stack.append(h)
                    return 11 - n - 2 * leaves
                caps.append((sidecap(u, v), sidecap(v, u)))
        stats['forests_after_component_leaf_budget'] += 1
        orders[tuple(sorted(map(len, gs)))] += 1
        marked = set()
        for zr in rows:
            for zc in cols:
                if (zr, zc) in edges:
                    continue
                key = tuple(sorted(treecode(g, cs, colors, (zr, zc))
                                   for g, cs in zip(gs, centers)))
                if key in marked:
                    continue
                marked.add(key)
                label = dict(zip([r for r in rows if r != zr], Y))
                label.update(zip([c for c in cols if c != zc], X))
                label[zr] = label[zc] = Z
                yield [(label[r], label[c]) for r, c in edges], caps

def options(E, caps):
    opts = [set() for _ in E]
    for rev in (False, True):
        # Enumerate the pure side U, not the position of z in the partition.
        rr = (X if rev else Y) + (Z,)
        tightheads = mask(rr[:-1])
        arcs = [(v, u) if rev else (u, v) for u, v in E]
        row = {u: 0 for u in rr}
        index = {}
        for j, (u, v) in enumerate(arcs):
            row[u] |= bit(v)
            index[u, v] = j
        for k in range(2, 9):
            for us in combinations(rr, k):
                U = mask(us)
                hits = twice = 0
                for u in us:
                    twice |= hits & row[u]
                    hits |= row[u]
                outside = hits & ~U
                if pc(outside) > 3 or not outside:
                    continue
                need = max(4 - pc(row[u]) + (u != Z) for u in us)
                demand = sum(4 - pc(row[u]) for u in us)
                for v in members(outside & ~twice):
                    u = next(u for u in us if row[u] & bit(v))
                    j = index[u, v]
                    cr, cc = caps[j]
                    if rev:
                        cr, cc = cc, cr
                    if 12 - k > cr or k - 1 > cc:
                        continue
                    forced = outside ^ bit(v)
                    free = ALL & ~(U | outside)
                    for extra in combinations(members(free), 2 - pc(forced)):
                        S = forced | mask(extra)
                        W = ALL ^ (U | S)
                        inside = pc((U | S) & tightheads)
                        if inside < need or 3 * inside < demand:
                            continue
                        # Outside tight heads can receive at most 7-k nongate
                        # arcs apiece: their own row is outside but loopless.
                        if inside < 7 and (7-k < 2 or (7-k == 2 and 7-inside > 2)):
                            continue
                        L, R = (W, U) if rev else (U, W)
                        opts[j].add((L, R))
    return [sorted(o) for o in opts]

def compatible(E, opts):
    # Arc consistency for the paper's incident-fragment disjointness.
    pairs = [(i, j, 1 if u == a else 0)
             for i, (u, v) in enumerate(E) for j, (a, b) in enumerate(E)
             if i != j and (u == a or v == b)]
    changed = True
    while changed:
        changed = False
        for i, j, side in pairs:
            supports = {p[side] for p in opts[j]}
            kept = [p for p in opts[i] if any(not (p[side] & s) for s in supports)]
            if not kept:
                return False
            if len(kept) < len(opts[i]):
                opts[i] = kept
                changed = True
    return True

deletions = [mask(s) for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 121

def reach(start, alive, adj):
    got = todo = bit(start)
    while todo:
        b = todo & -todo
        todo ^= b
        add = adj[b.bit_length()-1] & alive & ~got
        todo |= add
        got |= add
    return got

def shared(E, opts):
    H = set(E)
    pool = IDPool()
    a = {(u,v): pool.id(('a',u,v)) for u in V for v in V if u != v
         and not (u not in X and v not in Y)}
    gates = [a[u,v] for u in X for v in Y]
    with Solver(name='g4') as sat:
        def equal(lits, b):
            sat.append_formula(CardEnc.equals(lits=lits, bound=b, vpool=pool).clauses)
        equal(gates, 2)
        for group in ([[a[u,v] for v in Y] for u in X] +
                      [[a[u,v] for u in X] for v in Y]):
            for x, y in combinations(group, 2):
                sat.add_clause([-x, -y])
        for w in V:
            equal([x for (u,v), x in a.items() if u == w],
                  (3 if w in X else 4) - sum(u == w for u,v in E))
            equal([x for (u,v), x in a.items() if v == w],
                  (3 if w in Y else 4) - sum(v == w for u,v in E))
        for j, os in enumerate(opts):
            ws = []
            for t, (L,R) in enumerate(os):
                w = pool.id(('w',j,t))
                ws.append(w)
                for (u,v), x in a.items():
                    if L & bit(u) and R & bit(v):
                        sat.add_clause([-w,-x])
            sat.add_clause(ws)
        while sat.solve():
            stats['shared_models_checked'] += 1
            pos = set(x for x in sat.get_model() if x > 0)
            A = H | {e for e,x in a.items() if x in pos}
            out = [mask(v for u,v in A if u == i) for i in V]
            inc = [mask(u for u,v in A if v == i) for i in V]
            assert len(A) == 53 and all((pc(out[i]),pc(inc[i])) ==
                ((3 if i in X else 4),(3 if i in Y else 4)) for i in V)
            fails = set()
            for S in deletions:
                alive = ALL ^ S
                root = next(members(alive))
                for rev, adj in ((False,out),(True,inc)):
                    U = reach(root, alive, adj)
                    if U != alive:
                        W = alive ^ U
                        fails.add((W,U) if rev else (U,W))
            if fails:
                for L,R in fails:
                    sat.add_clause([x for (u,v),x in a.items() if L & bit(u) and R & bit(v)])
                continue
            cert = []
            for u,v in sorted(A):
                tmp = out.copy()
                tmp[u] ^= bit(v)
                for S in deletions:
                    if pc(S) != 2 or S & (bit(u)|bit(v)):
                        continue
                    L = reach(u, ALL ^ S, tmp)
                    if not L & bit(v):
                        R = ALL ^ (L | S)
                        assert [(i,j) for i,j in A if L & bit(i) and R & bit(j)] == [(u,v)]
                        cert.append(((u,v),tuple(members(S)),tuple(members(L))))
                        break
            assert len(cert) == 53
            print('COUNTEREXAMPLE X=0..6 Y=7..13 z=14', sorted(A))
            print('intact 121/121; certificates ((tail,head), S, L), R=complement:', cert)
            return True
    return False

stats, orders, coverage = Counter(), Counter(), Counter()
for E, caps in prefixes():
    stats['inequivalent_nonadjacent_z_marks'] += 1
    assert len(set(E)) == 13 and all(u != v for u,v in E)
    opts = options(E, caps)
    n = sum(bool(o) for o in opts)
    coverage[n] += 1
    if n < 13:
        continue
    stats['all_individual'] += 1
    if not compatible(E, opts):
        continue
    stats['shared_SAT_instances'] += 1
    if shared(E, opts):
        stats['certified'] += 1
        break
else:
    print('EXHAUSTED')
print('counts', dict(stats))
print('unmarked forest counts by component orders', sorted(orders.items()))
print('marked forests by number of pivots with an individual option', sorted(coverage.items()))
```
