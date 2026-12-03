```python
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

V = tuple(range(11))
A, B = V[:5], V[5:]
U, AM, BM = 2047, 31, 2016
def mask(vs): return sum(1 << v for v in vs)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

E = [(u,v) for u in B for v in A] + [
    (u,v) for P in (A,B) for u in P for v in P if u != v]
idx = {e:i for i,e in enumerate(E)}
H = (1 << 30) - 1
assert len(E) == 80
rows = [mask(i for i,e in enumerate(E) if e[0] == u) for u in V]
cols = [mask(i for i,e in enumerate(E) if e[1] == u) for u in V]
delsets = [mask(t) for d in range(3) for t in combinations(V,d)]
assert len(delsets) == 67
row_to = [[mask(idx[u,v] for v in bits(Y) if (u,v) in idx)
           for Y in range(2048)] for u in V]
def crossing(X,Y): return sum(row_to[u][Y] for u in bits(X))

parts = []
for S in delsets[12:]:
    assert S.bit_count() == 2
    R = U ^ S
    X = (R-1) & R
    while X:
        Y = R ^ X
        parts.append((X,S,Y,crossing(X,Y)))
        X = (X-1) & R
assert len(parts) == 55*510

shapes = [
    ("4K2", [(0,5),(1,6),(2,7),(3,8)]),
    ("P4+K2", [(0,5),(0,6),(1,6),(2,7)]),
    ("P3(A)+2K2", [(0,5),(0,6),(1,7),(2,8)]),
    ("P3(B)+2K2", [(0,5),(1,5),(2,6),(3,7)])]

def autos(F):
    F = set(F)
    return [p+q for p in permutations(A) for q in permutations(B)
            if all((p[u],q[v-5]) in F for u,v in F)]

def reach(adj, start, live):
    seen = front = start
    while front:
        nbr = 0
        for u in bits(front):
            nbr |= adj[u]
        front = nbr & live & ~seen
        seen |= front
    return seen

def failures(adj):
    rev = [mask(u for u in V if adj[u] >> v & 1) for v in V]
    bad = []
    for S in delsets:
        L = U ^ S
        root = L & -L
        X = reach(adj,root,L)
        Y = reach(rev,root,L)
        if X != L: bad.append((X,S,L^X))
        if Y != L: bad.append((L^Y,S,Y))
    return bad

def certify(adj, F, mark):
    assert not failures(adj)
    arcs = [(u,v) for u in V for v in bits(adj[u])]
    assert all(u != v for u,v in arcs)
    assert {(u,v) for u,v in arcs if u in A and v in B} == set(F)
    indeg = [sum(w == v for _,w in arcs) for v in V]
    assert indeg == [4+(v==mark) if v in A else 3 for v in V]
    assert [r.bit_count() for r in adj] == [3]*5+[4]*6
    witnesses = []
    for u,v in arcs:
        for S in delsets:
            if S.bit_count() != 2 or S & ((1<<u)|(1<<v)): continue
            g = adj.copy()
            g[u] ^= 1<<v
            X = reach(g,1<<u,U^S)
            if X >> v & 1: continue
            Y = U ^ (S|X)
            assert [(i,j) for i in bits(X) for j in bits(adj[i]&Y)] == [(u,v)]
            witnesses.append((u,v,X,S,Y))
            break
        else: raise AssertionError(("removable",u,v))
    print("CERTIFICATE masks",adj,"degree-in",indeg,"strong checks",len(delsets),
          "witnesses (tail,head,X,S,Y)",witnesses,flush=True)

def closure(pos,neg,groups):
    while True:
        old = pos,neg
        for g,lo,hi in groups:
            avail = g & ~neg
            a,p = avail.bit_count(), (g & pos).bit_count()
            if a < lo or p > hi: return None
            if a == lo: pos |= avail
            if p == hi: neg |= g & ~pos
        if old == (pos,neg): return pos,neg

def shard(F,mark,aut,geom):
    pool = IDPool(start_from=81)
    cnf = []
    def lits(g): return [i+1 for i in bits(g)]
    def exact(g,d):
        ls = lits(g)
        for t in combinations(ls,d+1): cnf.append([-x for x in t])
        for t in combinations(ls,len(ls)-d+1): cnf.append(list(t))
    groups = []
    for u in V:
        od = (3 if u in A else 4) - sum(i==u for i,j in F)
        idg = (4+(u==mark) if u in A else 3) - sum(j==u for i,j in F)
        for g,d in ((rows[u],od),(cols[u],idg)):
            exact(g,d)
            groups.append((g,d,d))
    for u in V:
        g = H & (cols[u] if u in A else rows[u])
        groups.append((g,1,g.bit_count()))
    groups.append((H,10,10))
    cnf.extend(CardEnc.equals(lits(H),bound=10,vpool=pool,
                              encoding=EncType.seqcounter).clauses)
    # Ten undirected heavy edges on eleven vertices: cut clauses force a tree.
    for T in range(1,1024):
        cnf.append([i+1 for i,(u,v) in enumerate(E[:30])
                    if ((T>>u) ^ (T>>v)) & 1])
    for u,w in combinations(B,2):
        for v,z in combinations(A,2):
            cnf.append([-1-idx[i,j] for i in (u,w) for j in (v,z)])
    for perm in aut:
        if perm[mark] != mark or perm == V: continue
        moved = [(i+1,idx[perm[u],perm[v]]+1) for i,(u,v) in enumerate(E)
                 if (perm[u],perm[v]) != (u,v)]
        pref = []
        for j,(a,b) in enumerate(moved):
            cnf.append(pref+[-a,b])
            if j+1 < len(moved):
                h = pool.id()
                cnf.extend([pref+[a,b,h],pref+[-a,-b,h]])
                pref = [-h]

    zeros, options = [], []
    for X,S,Y,c,mixed_ok in geom:
        es = c & H
        zero_possible = True
        for g,lo,hi in groups:
            d = lo - (g & ~c).bit_count()
            if d > 0:
                zero_possible = False
                es = (es & g) if d == 1 else 0
                if not es: break
        if zero_possible: zeros.append(c)
        if es and mixed_ok and min(X.bit_count(),Y.bit_count()) >= 2:
            options.append((X,Y,c,es))
    zeros = sorted(set(zeros),key=int.bit_count)
    # Short necessary connectivity cuts upfront; remaining failures are separated lazily.
    cnf.extend(lits(c) for c in zeros if c.bit_count() <= 12)
    W = [[] for _ in range(30)]
    marks = {}
    def member(i,side,v):
        key = i,side,v
        if key not in marks: marks[key] = pool.id()
        return marks[key]
    for X,Y,c,es in options:
        for i in bits(es):
            e = 1<<i
            forced = closure(e,c^e,groups)
            if forced is None: continue
            p,z = forced
            if any(not (m & ~z) for m in zeros): continue
            w = pool.id()
            W[i].append(w)
            cnf.extend([[-w,k] for k in lits(p)])
            cnf.extend([[-w,-k] for k in lits(z)])
            cnf.extend([[-w,member(i,0,v)] for v in bits(X)])
            cnf.extend([[-w,member(i,1,v)] for v in bits(Y)])
    for i,ws in enumerate(W): cnf.append([-i-1]+ws)
    # Lemma 2.1: disjoint X for a common head, disjoint Y for a common tail.
    for side,ends in ((0,A),(1,B)):
        for t in ends:
            for v in V:
                ls = [marks[i,side,v] for i,e in enumerate(E[:30])
                      if e[1-side] == t and (i,side,v) in marks]
                cnf.extend([[-j,-k] for j,k in combinations(ls,2)])

    name = None
    for candidate in ("cadical195","cadical153","g4"):
        try:
            solver = Solver(name=candidate,bootstrap_with=cnf)
            name = candidate
            break
        except Exception as ex:
            if type(ex).__name__ != "NoSuchSolverError": raise
    if name is None: raise RuntimeError("no SAT solver")
    start = monotonic()
    models = added = 0
    status = "UNKNOWN"
    with solver:
        while monotonic()-start < 15:
            solver.conf_budget(600)
            ans = solver.solve_limited()
            if ans is None: continue
            if not ans:
                status = "UNSAT"
                break
            models += 1
            model = set(solver.get_model())
            adj = [0]*11
            for u,v in F: adj[u] |= 1<<v
            for i,(u,v) in enumerate(E):
                if i+1 in model: adj[u] |= 1<<v
            bad = failures(adj)
            if not bad:
                certify(adj,F,mark)
                status = "SAT"
                break
            cuts = {crossing(X,Y) for X,S,Y in bad}
            for X,S,Y in bad:
                assert not any((X>>u)&(Y>>v)&1 for u,v in F)
            for c in cuts: solver.add_clause(lits(c))
            added += len(cuts)
        conflicts = solver.accum_stats()["conflicts"]
    return status, sum(map(len,W)), len(zeros), models, added, conflicts, round(monotonic()-start,2)

def run():
    totals = {}
    for label,F in shapes:
        aut = autos(F)
        reps = [v for v in A if min(p[v] for p in aut) == v]
        fo = [mask({v for u,v in F if X>>u&1}) for X in range(32)]
        fi = [mask({u for u,v in F if Y>>(v-5)&1}) for Y in range(64)]
        geom = []
        for X,S,Y,c in parts:
            xa,yb = X&AM,Y&BM
            if fo[xa] & Y: continue
            ok = ((not xa or fo[xa].bit_count()+(S&AM).bit_count() >= 3)
                  and (not yb or fi[yb>>5].bit_count()+(S&BM).bit_count() >= 3))
            geom.append((X,S,Y,c,ok))
        print(label,"F",F,"mark reps",reps,"automorphisms",len(aut),flush=True)
        for v in reps:
            r = shard(F,v,aut,geom)
            print("  mark",v,"(status,witness options,zero cuts,models,lazy cuts,conflicts,solver secs)",r,flush=True)
            totals[r[0]] = totals.get(r[0],0)+1
            if r[0] == "SAT": return
    print("SHARD TOTALS",totals,flush=True)
run()
```
