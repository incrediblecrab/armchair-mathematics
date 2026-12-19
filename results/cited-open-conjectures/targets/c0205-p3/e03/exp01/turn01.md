```python
import os, tempfile, time

engine = r'''
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Minisat22

V = range(14)
H = range(7)
F = (1 << 14) - 1
t = lambda v: (v + 7) % 14
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

deletions = [sum(1 << v for v in s) for k in range(3) for s in combinations(V,k)]
assert len(deletions) == 106
trees = [tuple(sorted(tuple(sorted(e)) for e in T.edges()))
         for T in nx.nonisomorphic_trees(7)]
assert len(trees) == 11

def reach(rows, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def transpose(rows):
    return [sum(1 << i for i in V if rows[i] >> j & 1) for j in V]

def failed_cuts(rows):
    rev = transpose(rows)
    bad = set()
    for s in deletions:
        live = F ^ s
        start = (live & -live).bit_length()-1
        x = reach(rows,start,live)
        if x != live:
            bad.add((x, live ^ x))
        y = reach(rev,start,live)
        if y != live:
            bad.add((live ^ y, y))
    return bad

def blocker(rows,x,y):
    altered = rows.copy()
    altered[x] ^= 1 << y
    for s in deletions:
        if s & ((1 << x) | (1 << y)):
            continue
        l = reach(altered,x,F ^ s)
        if not (l >> y & 1):
            r = F ^ (s | l)
            assert [(u,v) for u in bits(l) for v in bits(rows[u] & r)] == [(x,y)]
            return (s,l)
    return None

def assess(rows, support):
    assert not failed_cuts(rows)
    rev = transpose(rows)
    deg = [(rev[i].bit_count(),rows[i].bit_count()) for i in V]
    assert all(not (rows[i] >> i & 1) and deg[i][0] == deg[t(i)][1] for i in V)
    assert all(deg[i][1] >= 4 and deg[t(i)][1] == 3 for i in H)
    assert all(bool(rows[i] >> j & 1) == bool(rows[t(j)] >> t(i) & 1)
               for i in V for j in V)
    good = []
    for i,j in support:
        w = blocker(rows,i,t(j))
        if i != j:
            assert (w is None) == (blocker(rows,j,t(i)) is None)
        if w is not None:
            good.append((i,j))
    if len(good) == len(support):
        cert = {(i,j):blocker(rows,i,j) for i in V for j in bits(rows[i])}
        assert all(w is not None for w in cert.values())
        print("HIT: masks",rows,"(in,out)",deg,flush=True)
        print("intact (S mask, forward count, reverse count)",
              [(s,reach(rows,next(bits(F^s)),F^s).bit_count(),
                reach(rev,next(bits(F^s)),F^s).bit_count()) for s in deletions])
        print("all blockers (tail,head):(S mask,L mask)",cert,flush=True)
    return good

def search(tree, diag, requested, seconds):
    end = monotonic() + seconds
    support = tuple(tree) + (() if diag is None else ((diag,diag),))
    req = set(requested)
    assert req <= set(support)
    oriented = {(i,j) for a,b in req for i,j in ((a,b),(b,a))}
    fixed = {(i,j) for a,b in support for i,j in ((a,b),(b,a))}
    inc = {i:sorted(j for u,j in oriented if u == i) for i in H}
    hd = [sum(u == i for u,j in fixed) for i in H]
    G = nx.Graph()
    G.add_edges_from(req)
    component_bounds = []
    for cc in nx.connected_components(G):
        m = sum(i != j and i in cc for i,j in req)
        d = sum(i == j and i in cc for i,j in req)
        # R_ij and R_ji have sizes summing to 12 for each tree edge.
        # For a diagonal, choose the witness or its reflection with |R| >= 6.
        # At a given tail all chosen R sets are disjoint, and omit the tail
        # and every out-neighbor except the chosen heavy heads.
        cap = sum(13 - max(4,hd[i]) + len(inc[i]) for i in cc)
        slack = cap - 12*m - 6*d
        if slack < 0:
            return 'COUNT-UNSAT', None
        component_bounds.append((cc,slack))

    pool = IDPool()
    fresh = pool.id
    one = fresh()
    clauses = [[one]]
    def add(c):
        z = set(c)
        if one in z or any(-v in z for v in z):
            return
        z.discard(-one)
        clauses.append(sorted(z))
    def card(xs,k,lower=False):
        if lower:
            if k <= 0: return
            if k > len(xs): add([]); return
            enc = CardEnc.atleast(xs,bound=k,vpool=pool)
        else:
            if k >= len(xs): return
            if k < 0: add([]); return
            enc = CardEnc.atmost(xs,bound=k,vpool=pool)
        clauses.extend(enc.clauses)

    A = [[-one if i==j else fresh() for j in H] for i in H]
    C = [[0]*7 for _ in H]
    for i in H:
        for j in range(i,7):
            C[i][j] = C[j][i] = fresh()
    arc = [[-one]*14 for _ in V]
    for i in H:
        for j in H:
            arc[i][j] = arc[t(j)][t(i)] = A[i][j]
            arc[t(i)][j] = C[i][j]
            arc[i][t(j)] = one if (i,j) in fixed else -one
        card([A[i][j] for j in H if i!=j],4-hd[i],True)
        row = [A[j][i] for j in H if i!=j] + C[i]
        card(row,3)
        card(row,3,True)

    R = {e:[fresh() for _ in V] for e in sorted(oriented)}
    L = {(i,j):([R[j,i][t(v)] for v in V] if i!=j else [fresh() for _ in V])
         for i,j in sorted(oriented)}
    for e in sorted(req):
        i,j = e
        x,y = i,t(j)
        l,r = L[e],R[e]
        add([l[x]]); add([r[y]])
        sep = [fresh() for _ in V]
        for v in V:
            add([-l[v],-r[v]])
            add([l[v],r[v],sep[v]])
            add([-sep[v],-l[v]]); add([-sep[v],-r[v]])
        card(sep,2)
        card(sep,2,True)
        if i==j: card(r,6,True)
        add([r[v] for v in V if v!=y])
        add([l[v] for v in V if v!=x])
        for a in V:
            for b in V:
                if (a,b)!=(x,y) and arc[a][b]!=-one:
                    add([-l[a],-r[b],-arc[a][b]])

    for i in H:
        for j,k in combinations(inc[i],2):
            for v in V:
                add([-R[i,j][v],-R[i,k][v]])
                add([-L[j,i][v],-L[k,i][v]])

    for cc,slack in component_bounds:
        gaps = []
        for i in sorted(cc):
            for v in V:
                if v==i or arc[i][v]==one:
                    continue
                gap = fresh()
                gaps.append(gap)
                add([gap,arc[i][v]] + [R[i,j][v] for j in inc[i]])
        card(gaps,slack)

    def cut(x,y):
        return {arc[i][j] for i in bits(x) for j in bits(y)}
    for s in deletions:
        x = 127 & ~s
        y = (127<<7) & ~s
        add(cut(x,y)); add(cut(y,x))

    with Minisat22(bootstrap_with=clauses) as sol:
        while monotonic()<end:
            sol.conf_budget(1400)
            res = sol.solve_limited()
            if res is None: continue
            if not res: return 'UNSAT',None
            model = set(sol.get_model())
            rows = [sum(1<<j for j in V if arc[i][j] in model) for i in V]
            bad = failed_cuts(rows)
            if not bad:
                good = assess(rows,support)
                assert req <= set(good)
                return 'SAT',(rows,good)
            for x,y in sorted(bad):
                z = cut(x,y)
                assert one not in z
                z.discard(-one)
                sol.add_clause(sorted(z))
    return 'UNKNOWN',None
'''

with tempfile.NamedTemporaryFile(mode="w", prefix="tree14_", suffix=".py", delete=False) as f:
    f.write(engine)
    print("engine for subsequent runs:", f.name, flush=True)
exec(engine)

start = time.monotonic()
for idx,tree in enumerate(trees):
    results = [search(tree,d,tree+((d,d),),1)[0] for d in H]
    assert results == ['COUNT-UNSAT']*7
    status,model = search(tree,None,tree,13)
    print("tree",idx,tree,"all seven diagonal choices:",results[0],
          "no diagonal:",status,flush=True)
    if model: break
else:
    # First measure simultaneous criticality on intact graphs, not on SAT
    # assignments that have only the blockers but fail a deletion check.
    import random
    rng = random.Random(31414)
    for idx,tree in enumerate(trees):
        if time.monotonic()-start > 268: break
        best = (-1,None)
        for q in (4,3,2,0):
            trials = list(combinations(tree,q))
            rng.shuffle(trials)
            for chosen in trials[:2 if q else 1]:
                status,model = search(tree,None,chosen,1.7)
                if model and len(model[1]) > best[0]:
                    best = (len(model[1]),model)
            if best[0] >= q and best[0] > 0: break
        print("no-diagonal simultaneous lower bound",idx,best,flush=True)
```
