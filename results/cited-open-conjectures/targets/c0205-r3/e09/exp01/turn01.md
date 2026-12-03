```python
from itertools import combinations, combinations_with_replacement, islice
from time import monotonic
import numpy as np
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
V = range(14)
A, B = range(7), range(7, 14)
ALL = (1 << 14) - 1
U = {0, 1, 7, 8, 9, 10}
S0 = {2, 11}
W = set(V) - U - S0
mark = (7, 3)
outdeg = [3]*7 + [4]*7
indeg = [4]*7 + [3]*7

def mask(xs):
    return sum(1 << x for x in xs)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def var(i, j):
    return 14*i + j + 1

DELS = [mask(s) for k in range(3) for s in combinations(V, k)]
assert len(DELS) == 106
Z = np.arange(1 << 14, dtype=np.int32)
PC = np.array([int(x).bit_count() for x in Z], dtype=np.int8)
L0, R0 = [], []
for s in DELS[15:]:
    l = Z[((Z & s) == 0) & (PC >= 2) & (PC <= 10)]
    L0.append(l)
    R0.append(ALL ^ s ^ l)
L0, R0 = np.concatenate(L0), np.concatenate(R0)
stride = sum(1 << (14*i) for i in V)
colrect = [stride*x for x in range(1 << 14)]
rowrect = [0]*(1 << 14)
for x in range(1, 1 << 14):
    b = x & -x
    rowrect[x] = rowrect[x ^ b] | (ALL << (14*(b.bit_length()-1)))

def transpose(rows):
    t = [0]*14
    for i, r in enumerate(rows):
        for j in bits(r):
            t[j] |= 1 << i
    return t

def reach(rows, rootbit, live):
    seen = todo = rootbit
    while todo:
        new = 0
        for i in bits(todo):
            new |= rows[i]
        todo = new & live & ~seen
        seen |= todo
    return seen

def deletion_checks(rows):
    rev = transpose(rows)
    bad, counts = set(), []
    for s in DELS:
        live = ALL ^ s
        root = live & -live
        f = reach(rows, root, live)
        r = reach(rev, root, live)
        counts.append((s, f.bit_count(), r.bit_count()))
        if f != live:
            bad.add((f, live ^ f))
        if r != live:
            bad.add((live ^ r, r))
    return bad, counts

def critical_cuts(rows, edges):
    found = {}
    for i, j in edges:
        assert rows[i] & (1 << j)
        h = rows.copy()
        h[i] ^= 1 << j
        for s in DELS:
            if s & ((1 << i) | (1 << j)):
                continue
            live = ALL ^ s
            l = reach(h, 1 << i, live)
            if not (l & (1 << j)):
                r = live ^ l
                assert [(a,b) for a in bits(l) for b in bits(rows[a] & r)] == [(i,j)]
                found[i,j] = (l, s, r)
                break
    return found

def placement(p, q):
    # State bits: 1 = marked endpoint used; 2 = separator endpoint used.
    def choose(state, marked, terminal, ordinary):
        v = ([marked] if state & 1 else []) + ([terminal] if state & 2 else [])
        return v + ordinary[:2-len(v)]
    matching = set(zip([0,1], choose(p, 7, 11, [8,9,10])))
    matching.update(zip(choose(q, 3, 2, [4,5,6]), [12,13]))
    fixed = matching | {mark, (0,1),(1,0),(0,2),(1,2),
                         (12,13),(13,12),(11,12),(11,13)}
    poss = {(i,j) for i in V for j in V if i != j
            and (i >= 7 or j < 7 or (i,j) in matching)
            and (i not in U or j not in W or (i,j) == mark)}
    lines = [({(i,j) for j in V}, outdeg[i]) for i in V]
    lines += [({(i,j) for i in V}, indeg[j]) for j in V]
    while True:
        old = len(fixed), len(poss)
        for line, d in lines:
            allowed, must = line & poss, line & fixed
            if len(allowed) < d or len(must) > d:
                return None
            if len(allowed) == d:
                fixed |= allowed
            if len(must) == d:
                poss -= allowed - must
        if old == (len(fixed), len(poss)):
            break
    assert fixed <= poss
    return matching, fixed, poss, lines

def search(p, q, stop):
    setup = placement(p,q)
    if setup is None:
        print("degree propagation UNSAT", flush=True)
        return
    matching, fixed, poss, lines = setup
    free = poss - fixed
    pool = IDPool(start_from=197)
    base = [[var(*e)] for e in sorted(fixed)]
    for line, d in lines:
        xs = [var(*e) for e in sorted(line & free)]
        need = d - len(line & fixed)
        if xs:
            base.extend(CardEnc.equals(xs, need, vpool=pool).clauses)
        else:
            assert need == 0
    P = [mask(j for j in V if (i,j) in poss) for i in V]
    F = [mask(j for j in V if (i,j) in fixed) for i in V]
    PT, FT = transpose(P), transpose(F)
    good = np.ones(len(L0), dtype=bool)
    nt = np.zeros_like(L0)
    nh = np.zeros_like(L0)
    for i in V:
        bit = 1 << i
        il, ir = (L0 & bit) != 0, (R0 & bit) != 0
        co, ci = PC[P[i] & ~R0], PC[PT[i] & ~L0]
        good &= ~(il & (co < outdeg[i]-1) | ir & (ci < indeg[i]-1))
        # In a strong completion every vertex in L can reach the sole
        # crossing's tail inside L, and its head reaches all of R inside R.
        nt |= bit * (il & ((co < outdeg[i]) | ((F[i]&R0) != 0) | ((P[i]&L0) == 0)))
        nh |= bit * (ir & ((ci < indeg[i]) | ((FT[i]&L0) != 0) | ((PT[i]&R0) == 0)))
    good &= ((nt & (nt-1)) == 0) & ((nh & (nh-1)) == 0)
    l, r, nt, nh = L0[good], R0[good], nt[good], nh[good]
    freebits = sum(1 << (var(*e)-1) for e in free)
    cvars, zero_selectors, extra = {}, {}, []
    rawcount = domcount = 0
    with Solver(name='m22', bootstrap_with=base) as pre:
        if not pre.solve():
            print("degree SAT: UNSAT", flush=True)
            return
        for e in sorted(e for e in poss if e[0] >= 7 and e[1] < 7):
            i, j = e
            ev = var(i,j)
            cv = pool.id()
            if e == mark:
                cvars[e] = cv
                extra.append([cv])
                continue
            ix = (((l & (1<<i)) != 0) & ((r & (1<<j)) != 0)
                  & ((nt == 0) | (nt == (1<<i))) & ((nh == 0) | (nh == (1<<j))))
            allowed = freebits & ~(1 << (ev-1))
            rects = {rowrect[a] & colrect[b] & allowed
                     for a,b in zip(l[ix].tolist(),r[ix].tolist())}
            rawcount += len(rects)
            accepted, selectors = [], []
            for z in sorted(rects, key=lambda x:(x.bit_count(),x)):
                if len(accepted) < 400 and any(t & z == t for t in accepted):
                    continue
                neg = [-v-1 for v in bits(z)]
                if not pre.solve(assumptions=[ev]+neg):
                    continue
                accepted.append(z)
                if z not in zero_selectors:
                    w = zero_selectors[z] = pool.id()
                    extra.extend([[-w,u] for u in neg])
                selectors.append(zero_selectors[z])
            if selectors:
                cvars[e] = cv
                extra.extend([[-cv,ev],[-cv]+selectors])
            domcount += len(selectors)
    print("matching", sorted(matching), "possible critical heavy arcs",len(cvars),
          "distinct rectangles before/after degree screen",rawcount,domcount,flush=True)
    lo, hi, best = -1, min(11,len(cvars)), None
    empties, bypasses = set(), set()
    with Solver(name='m22',bootstrap_with=base+extra) as sat:
        while lo < hi and monotonic() < stop:
            target = 0 if lo < 0 else (lo+hi+1)//2
            act = pool.id()
            if target:
                cc = CardEnc.atleast(list(cvars.values()), target, vpool=pool)
                for clause in cc.clauses:
                    sat.add_clause([-act]+clause)
            while monotonic() < stop:
                sat.conf_budget(3000)
                ans = sat.solve_limited(assumptions=[act])
                if ans is None:
                    continue
                if not ans:
                    hi = target-1
                    break
                pos = set(v for v in sat.get_model() if v > 0)
                rows = [mask(j for j in bits(P[i]) if var(i,j) in pos) for i in V]
                assert [z.bit_count() for z in rows] == outdeg
                assert [z.bit_count() for z in transpose(rows)] == indeg
                bad, checks = deletion_checks(rows)
                if bad:
                    for ll,rr in sorted(bad):
                        if (ll,rr) not in empties:
                            sat.add_clause([var(i,j) for i in bits(ll) for j in bits(P[i]&rr)])
                            empties.add((ll,rr))
                    continue
                edges = [(i,j) for i in V for j in bits(rows[i])]
                heavy = [e for e in edges if e[0]>=7 and e[1]<7]
                assert len(edges)==49 and len(heavy)==11
                cuts = critical_cuts(rows,heavy)
                assert len(cuts)>=target and mark in cuts
                assert all(cv not in pos or e in cuts for e,cv in cvars.items())
                if len(cuts)>lo:
                    lo,best = len(cuts),rows
                    print("attained",lo,"row masks",rows,"heavy cuts (L,S,R masks)",cuts,flush=True)
                if lo == 11:
                    print("HIT degree table",list(zip(outdeg,indeg)),
                          "106 checks (deleted mask,forward,reverse)",checks,
                          "all arc cuts",critical_cuts(rows,edges),flush=True)
                    return
                g = nx.DiGraph()
                g.add_nodes_from(V)
                g.add_edges_from(edges)
                for e in heavy:
                    if e in cuts or e not in cvars:
                        continue
                    g.remove_edge(*e)
                    paths = list(islice(nx.node_disjoint_paths(g,*e),3))
                    g.add_edge(*e)
                    assert len(paths)==3
                    interiors = [v for path in paths for v in path[1:-1]]
                    assert len(interiors)==len(set(interiors))
                    used = {arc for path in paths for arc in zip(path,path[1:])} | {e}
                    clause = tuple(sorted({-cvars[e]} | {-var(*a) for a in used if a in free}))
                    if clause not in bypasses:
                        sat.add_clause(list(clause))
                        bypasses.add(clause)
                break
            sat.add_clause([-act])
    print("RESULT",p,q,"optimum bounds",lo,hi,"empty cuts",len(empties),
          "bypass clauses",len(bypasses),"seconds",round(monotonic()-start,2),flush=True)

cases = list(combinations_with_replacement(range(4),2))
for idx,(p,q) in enumerate(cases):
    now = monotonic()
    stop = now + (start+280-now)/(len(cases)-idx)
    print("CASE",p,q,flush=True)
    search(p,q,stop)
```
