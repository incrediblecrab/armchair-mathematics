```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4
from pysat.card import ITotalizer

start = monotonic()
V = range(11)
A, B, z = range(5), range(5, 10), 10
ALL = (1 << 11) - 1
free = [(u, v) for u in V for v in V if u != v and
        ((u in A and v in A) or (u in B and v != z))]
fixed_routes = [(0, 5), (1, 6), (2, z), (z, 7)]
attachments = [(z, i) for i in A] + [(j, z) for j in B]
edges = free + fixed_routes + attachments
idx = {e: i for i, e in enumerate(edges)}
assert len(free) == 65 and len(idx) == len(edges)
F = (1 << len(free)) - 1
outdeg = [3]*5 + [4]*6
indeg = [4]*5 + [3]*5 + [4]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(it):
    return sum(1 << i for i in it)

def em(es):
    return mask(idx[e] for e in es)

def lits(m):
    return [i+1 for i in bits(m)]

row = [em(e for e in edges if e[0] == u) for u in V]
col = [em(e for e in edges if e[1] == u) for u in V]
ba = em((u, v) for u in B for v in A)
deleted = [mask(s) for j in range(3) for s in combinations(V, j)]
assert len(deleted) == 67

def unions(ms):
    ans = [0]*(ALL+1)
    for x in range(1, ALL+1):
        b = x & -x
        ans[x] = ans[x^b] | ms[b.bit_length()-1]
    return ans

rr, cc = unions(row), unions(col)
cuts = set()
for s in deleted:
    if s.bit_count() != 2:
        continue
    live = ALL ^ s
    x = live
    while x:
        y = live ^ x
        # A heavy endpoint of semidegree four forbids a singleton
        # on its side of a unique crossing; degree three forbids a zero crossing.
        if x.bit_count() >= 2 and y.bit_count() >= 2:
            cuts.add(rr[x] & cc[y])
        x = (x-1) & live

def exact(xs, d):
    assert 0 <= d <= len(xs)
    return ([[-a for a in c] for c in combinations(xs, d+1)] +
            [list(c) for c in combinations(xs, len(xs)-d+1)])

def minimal_sets(seq):
    ans = []
    for m in sorted(set(seq), key=lambda x: (x.bit_count(), x)):
        if not any((s & m) == s for s in ans):
            ans.append(m)
    return ans

triples = list(combinations(range(5), 3))
def perm(T, p, q):
    return tuple(sorted((1-i if p and i < 2 else
                         7-i if q and i >= 3 else i) for i in T))

def orbit(H, T):
    o = set()
    for p, q, r in product(range(2), repeat=3):
        h, t = perm(H, p, q), perm(T, p, r)
        o.update(((h, t), (t, h)))
    return o

reps = {}
for h, t in product(triples, repeat=2):
    o = orbit(h, t)
    reps[min(o)] = len(o)
assert sum(reps.values()) == 100

def build(H, T):
    hub = [(z, i) for i in H] + [(5+i, z) for i in T]
    fixed = em(fixed_routes + hub)
    heavy = ba | em(hub)
    cnf = []
    for m, d in zip(row+col, outdeg+indeg):
        cnf.extend(exact(lits(m & F), d-(m & fixed).bit_count()))

    # Contract the six fixed forest edges. With exactly five more
    # heavy edges, connectivity on the six components is equivalent to a tree.
    components = [{5} | {6+i for i in H}, {11} | set(T)]
    components += [{i} for i in range(5) if i not in T]
    components += [{6+i} for i in range(5) if i not in H]
    assert len(components) == 6
    for m in range(1, 1 << 5):
        side = set.union(*(components[i] for i in bits(m)))
        cnf.append([idx[5+i, j]+1 for i in range(5) for j in A
                    if (i in side) != (6+j in side)])

    conn = set()
    opts = {i: set() for i in bits(heavy)}
    for c in cuts:
        f = c & fixed
        if f and (f & (f-1) or not (f & heavy)):
            continue
        possible = f if f else c & ba
        noncross = (fixed | F) & ~c
        zero_possible = True
        for m, d in zip(row+col, outdeg+indeg):
            deficit = d - (m & noncross).bit_count()
            if deficit > 0:
                zero_possible = False
                possible = (possible & m) if deficit == 1 else 0
                if not possible:
                    break
        if not f and zero_possible:
            conn.add(c & F)
        for i in bits(possible):
            opts[i].add(c & F & ~(1 << i))
    cnf.extend(lits(m) for m in minimal_sets(conn))

    # Check each proposed unique crossing against the full base constraints
    # before encoding the simultaneous-witness problem.
    top = len(free)
    gates, slack = {}, []
    with Glucose4(bootstrap_with=cnf) as base:
        assert base.solve(), ("no degree-valid strongly connected tree", H, T)
        for i, choices in opts.items():
            top += 1
            r = top
            slack.append(r)
            present = [i+1] if i < len(free) else []
            clause = [r] + [-p for p in present]
            for blockers in minimal_sets(choices):
                off = [-v for v in lits(blockers)]
                if not base.solve(assumptions=present+off):
                    continue
                if blockers not in gates:
                    top += 1
                    gates[blockers] = top
                    cnf.extend([[-top, v] for v in off])
                clause.append(gates[blockers])
            cnf.append(clause)
    with ITotalizer(lits=slack, ubound=10, top_id=top) as tot:
        cnf.extend(tot.cnf.clauses)
        rhs = list(tot.rhs)
    return Glucose4(bootstrap_with=cnf), rhs, fixed

def reach(rows, root, live):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        add = rows[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

def certify(model, fixed):
    present = {x-1 for x in model if 1 <= x <= len(free)} | set(bits(fixed))
    rows, cols = [0]*11, [0]*11
    for i in present:
        u, v = edges[i]
        rows[u] |= 1 << v
        cols[v] |= 1 << u
    assert [m.bit_count() for m in rows] == outdeg
    assert [m.bit_count() for m in cols] == indeg
    for s in deleted:
        live = ALL ^ s
        u = (live & -live).bit_length()-1
        assert reach(rows, u, live) == reach(cols, u, live) == live
    he = sorted(edges[i] for i in present if outdeg[edges[i][0]] == indeg[edges[i][1]] == 4)
    assert len(he) == 11
    wit = []
    for u, v in he:
        rows[u] ^= 1 << v
        for s in deleted:
            if s & ((1 << u) | (1 << v)):
                continue
            x = reach(rows, u, ALL ^ s)
            if not (x >> v) & 1:
                y = ALL ^ (s | x)
                rows[u] |= 1 << v
                assert [(a,b) for a in bits(x) for b in bits(rows[a] & y)] == [(u,v)]
                wit.append((u, v, s, x))
                break
        rows[u] |= 1 << v
    return (len(wit), tuple(rows), tuple(wit))

print("attachment orbits", len(reps), "distinct cut masks", len(cuts), flush=True)
states = {}
best = None
def record(model, fixed, h, t):
    global best
    result = certify(model, fixed)
    if best is None or result[0] > best[0]:
        best = result
        print("BEST score, adjacency, (tail,head,S-mask,X-mask)", best,
              "H,T", h, t, flush=True)
    return result[0]

for (h,t), weight in sorted(reps.items()):
    sol, rhs, fixed = build(h,t)
    assert sol.solve()
    lo = record(sol.get_model(), fixed, h,t)
    sol.conf_budget(30000)
    hit = sol.solve_limited(assumptions=[-rhs[0]])
    if hit:
        assert record(sol.get_model(), fixed, h,t) == 11
        break
    hi = 10 if hit is False else 11
    states[h,t] = [sol,rhs,fixed,lo,hi]
    print("all-11", h,t,"weight",weight,"SAT?",hit,"initial score",lo,
          "seconds",round(monotonic()-start,1), flush=True)

if best[0] < 11:
    print("all-11 UNSAT attachment count",
          sum(reps[p] for p,st in states.items() if st[4] < 11), flush=True)
    for (h,t), st in states.items():
        sol,rhs,fixed,lo,hi = st
        while lo < hi and monotonic()-start < 260:
            k = (lo+hi+1)//2
            sol.conf_budget(30000)
            sat = sol.solve_limited(assumptions=[-rhs[11-k]])
            if sat is None:
                break
            if sat:
                score = record(sol.get_model(), fixed, h,t)
                assert score >= k
                lo = score
            else:
                hi = k-1
        st[3:] = [lo,hi]
        print("maximum interval", h,t,lo,hi, flush=True)
    hist = Counter()
    for p,st in states.items():
        hist[tuple(st[3:])] += reps[p]
        st[0].delete()
    print("attachment-weighted maximum intervals",sorted(hist.items()),
          "best", best, "seconds",round(monotonic()-start,1), flush=True)
```
