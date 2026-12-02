```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Glucose4

def members(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def incoming(r):
    return sum(1 << v for v in (*range(r), *range(3, 6-r)))

def transpose(g):
    h = [0] * len(g)
    for u, row in enumerate(g):
        for v in members(row):
            h[v] |= 1 << u
    return h

def side(g, ports):
    union = [0] * (1 << len(g))
    for U in range(1, len(union)):
        b = U & -U
        union[U] = union[U ^ b] | g[b.bit_length()-1]
        if (union[U] & ~U).bit_count() + (U & ports).bit_count() < 3:
            return False
    return True

def local_score(g, I):
    def feasible():
        return side(g, 7) and side(transpose(g), I)
    assert feasible()
    assert all(max(a.bit_count() + (u < 3), b.bit_count() + ((I >> u) & 1)) >= 4
               for u, (a, b) in enumerate(zip(g, transpose(g))))
    red = []
    for u, row in enumerate(g):
        for v in members(row):
            g[u] ^= 1 << v
            if feasible():
                red.append((u, v))
            g[u] ^= 1 << v
    return red

def encode(r):
    n, T, I = 7, 7, incoming(r)
    p = IDPool()
    E = {(u, v): p.id() for u in range(n) for v in range(n) if u != v}
    ends = {e: uv for uv, e in E.items()}
    cuts = set()
    for U in range(1, 1 << n):
        A = list(members(U))
        C = list(members(127 ^ U))
        for rev, ports in [(False, T), (True, I)]:
            d = 2 - (U & ports).bit_count()
            if d >= 0:
                for S in combinations(C, d):
                    cuts.add(frozenset(E[v, u] if rev else E[u, v]
                                       for u in A for v in C if v not in S))
    minimal = []
    for c in sorted(cuts, key=lambda a: (len(a), sorted(a))):
        if not any(k <= c for k in minimal):
            minimal.append(c)
    cnf = [sorted(c) for c in minimal]
    high = [[p.id() for u in range(n)] for _ in range(2)]
    tight = [[p.id() for u in range(n)] for _ in range(2)]
    for u in range(n):
        cnf.append([high[0][u], high[1][u]])
        for rev, ports in enumerate((T, I)):
            L = 4 - ((ports >> u) & 1)
            star = [E[v, u] if rev else E[u, v] for v in range(n) if v != u]
            z, t = high[rev][u], tight[rev][u]
            for a in combinations(star, len(star) - L + 1):
                cnf.append([-z, *a])
            for a in combinations(star, L):
                cnf.append([z, *(-e for e in a)])
            # t means this endpoint can block a connectivity-preserving
            # deletion because its (4,3) or (3,4) pair would become (3,3).
            cnf.extend([[-t, z], [-t, -high[1-rev][u]]])
            for a in combinations(star, L + 1):
                cnf.append([-t, *(-e for e in a)])

    support = {e: [] for e in E.values()}
    for c in minimal:
        eligible = []
        for e in sorted(c):
            u, v = ends[e]
            # If e alone hits c, these are upper bounds on its endpoint degrees.
            maxout = n + ((T >> u) & 1) - sum(ends[f][0] == u for f in c)
            maxin = n + ((I >> v) & 1) - sum(ends[f][1] == v for f in c)
            if min(maxout, maxin) >= 4:
                eligible.append(e)
        if eligible:
            w = p.id()
            cnf.append([-w, *eligible])
            for f in c.difference(eligible):
                cnf.append([-w, -f])
            for a, b in combinations(eligible, 2):
                cnf.append([-w, -a, -b])
            for e in eligible:
                u, v = ends[e]
                support[e].append(w)
                cnf.extend([[-w, -e, high[0][u]], [-w, -e, high[1][v]]])

    reds = []
    for (u, v), e in E.items():
        z = p.id()
        reds.append(z)
        cnf.append([-e, -high[0][u], -high[1][v], z, *support[e]])
        cnf.extend([[-z, e], [-z, high[0][u]], [-z, high[1][v]],
                    [-z, tight[0][u], tight[1][v]]])
    # Restricting redundant arcs to degree-blocked ones preserves the optimum:
    # otherwise delete that arc. Feasibility/no-(3,3) persist and removing
    # an arc cannot make another critical arc redundant.

    vector = [high[k][v] for v in range(n) for k in (0, 1)] + list(E.values())
    def lex_leq(other):
        pre = []
        for a, b in zip(vector, other):
            if a != b:
                cnf.append(pre + [-a, b])
                q = p.id()
                cnf.append(pre + [-a, -b, q])
                cnf.append(pre + [a, b, q])
                pre = [-q]

    def transform(perm, rev=False):
        lex_leq([high[k ^ rev][perm[v]] for v in range(n) for k in (0, 1)]
                + [E[perm[v], perm[u]] if rev else E[perm[u], perm[v]]
                   for u, v in E])
    for i, j in combinations(range(n), 2):
        if (((T >> i) ^ (T >> j) | (I >> i) ^ (I >> j)) & 1) == 0:
            s = list(range(n))
            s[i], s[j] = s[j], s[i]
            transform(s)
    s = list(range(n))
    for i, j in zip(members(T & ~I), members(I & ~T)):
        s[i], s[j] = s[j], s[i]
    transform(s, True)
    with ITotalizer(lits=reds, ubound=4, top_id=p.top) as card:
        cnf.extend(card.cnf.clauses)
        rhs = list(card.rhs)
    return cnf, rhs, E

seven = [[70, 69, 99, 82, 41, 28, 56], [80, 37, 43, 112, 74, 71, 28],
         [96, 21, 114, 81, 46, 73, 44], [68, 36, 17, 23, 106, 90, 43]]
lo = [3, 3, 3, 4]
for r in range(4):
    cnf, rhs, E = encode(r)
    ub = len(local_score(seven[r], incoming(r)))
    with Glucose4(bootstrap_with=cnf) as solver:
        for b in range(lo[r], ub):
            start = monotonic()
            timer = Timer(43, solver.interrupt)
            timer.start()
            try:
                ans = solver.solve_limited(assumptions=[-rhs[b]], expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                solver.clear_interrupt()
            print("size 7 overlap", r, "bound", b, "result", ans,
                  "seconds", round(monotonic()-start, 2), flush=True)
            if ans is False:
                lo[r] = max(lo[r], b+1)
            elif ans is True:
                positive = set(solver.get_model())
                rows = [sum(1 << v for v in range(7) if v != u and E[u, v] in positive)
                        for u in range(7)]
                red = local_score(rows, incoming(r))
                assert len(red) <= b
                seven[r] = rows
                print("witness rows", rows, "redundant", red, flush=True)
                break
    print("interval", r, lo[r], len(local_score(seven[r], incoming(r))), flush=True)

# Put the best independently found blocks together and verify the full graph
# without the local-cut criterion, SAT variables, or shortcut for light arcs.
scores = [len(local_score(g, incoming(r))) for r, g in enumerate(seven)]
r = scores.index(min(scores))
small = [[6, 9, 27, 22, 15], [38, 21, 11, 49, 44, 26], seven[r]]
incoming_masks = [25, 56, incoming(r)]
offset = [0, 5, 11]
G = [row << offset[j] for j, g in enumerate(small) for row in g]
for j in range(3):
    k = (j+1) % 3
    for u, v in zip(range(3), members(incoming_masks[k])):
        G[offset[j]+u] |= 1 << (offset[k]+v)

def reach(g, u, live):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        add = g[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

full = (1 << 18) - 1
live_sets = [full ^ sum(1 << i for i in S)
             for d in range(3) for S in combinations(range(18), d)]
H = transpose(G)
for live in live_sets:
    u = (live & -live).bit_length() - 1
    assert reach(G, u, live) == reach(H, u, live) == live
red, crit = [], 0
for u, row in enumerate(G):
    for v in members(row):
        G[u] ^= 1 << v
        if all(reach(G, u, L) & (1 << v) for L in live_sets
               if (L >> u) & (L >> v) & 1):
            red.append((u, v))
        else:
            crit += 1
        G[u] ^= 1 << v
deg = [(a.bit_count(), b.bit_count()) for a, b in zip(G, H)]
assert all(min(d) >= 3 and max(d) >= 4 for d in deg)
assert len(red) == 5 + 3 + min(scores)
print("global optimum interval", (5+3+min(lo), len(red)))
print("best full graph row masks", G)
print("degree pairs (out,in)", deg)
print("deletion sets passed, critical arcs, redundant arcs", len(live_sets), crit, red)
```
