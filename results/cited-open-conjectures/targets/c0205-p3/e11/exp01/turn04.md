```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

X, Y, V = tuple(range(7)), tuple(range(7,15)), tuple(range(15))
ALL = (1<<15)-1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def submasks(full):
    m = full
    while m:
        yield m
        m = (m-1)&full

def key(G,c,mark):
    def rec(v,p):
        return c[v], v == mark, tuple(sorted(rec(w,v) for w in G[v] if w != p))
    return min(rec(v,None) for v in nx.center(G))

parts = defaultdict(list)
for n in range(1,10):
    seen = set()
    for G in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        base = nx.bipartite.color(G)
        for flip in range(2):
            c = {v:base[v]^flip for v in G}
            for mark in [None]+[v for v in G if not c[v]]:
                if any(d > 4+(v == mark) for v,d in G.degree()):
                    continue
                if n > 1 and sum(d == 1 for _,d in G.degree()) > 11-n-(mark is not None):
                    continue
                k = key(G,c,mark)
                if k not in seen:
                    seen.add(k)
                    vs = sorted(G)
                    parts[n].append((tuple(c[v] for v in vs),
                                     -1 if mark is None else vs.index(mark),
                                     tuple((vs.index(u),vs.index(v)) for u,v in G.edges())))

@lru_cache(None)
def mixed(du,dv,sv):
    out = set()
    for sx in range(3):
        sy = 2-sx
        for lx in range(1,7-sx):
            rx = 7-sx-lx
            for ry in range(1,8-sy):
                ly = 8-sy-ry
                if du-1 > lx+sx or dv-1 > ry+sy or 4-du > ly+sy-1 or sv-dv > rx+sx-1:
                    continue
                a,b = max(0,4-lx-sx),max(0,4-ry-sy)
                if a>1 or b>1 or max(1,lx*a)+max(1,ry*b)>4:
                    continue
                out.add(lx+ly)
    return out

def screen(C):
    col,marks,es = [],[],[]
    for c,m,edges in C:
        o = len(col)
        col.extend(c)
        if m >= 0:
            marks.append(o+m)
        es.extend((o+a,o+b) if c[a] else (o+b,o+a) for a,b in edges)
    if sum(col) != 8 or len(marks) != 1:
        return
    order = sorted(V,key=col.__getitem__)
    new = {v:i for i,v in enumerate(order)}
    mark = new[marks[0]]
    E = tuple((new[u],new[v]) for u,v in es)
    adj = [[] for _ in V]
    nb = [0]*15
    for j,(u,v) in enumerate(E):
        for a,b in ((u,v),(v,u)):
            adj[a].append((j,b))
            nb[a] |= 1<<b
    deg = [len(d) for d in adj]
    P = [set() for _ in E]
    for full in (127,255<<7):
        for U in submasks(full):
            vs = tuple(bits(U))
            N = 0
            for v in vs:
                N |= nb[v]
            t = len(vs)
            z = 3-N.bit_count()
            if not 0 <= z <= full.bit_count()-t:
                continue
            if sum(deg[v] for v in vs) < t+((U>>mark)&1)+3-3*z:
                continue
            if any(4+(v == mark) > t-1+z+deg[v] for v in vs):
                continue
            for v in vs:
                for j,w in adj[v]:
                    if (nb[w]&U).bit_count() == 1:
                        P[j].add(U)
    M = [mixed(deg[u],deg[v],4+(v == mark)) for u,v in E]
    size = lambda U: U.bit_count() if U>>7 else 13-U.bit_count()
    dom = [m | {size(U) for U in p} for m,p in zip(M,P)]
    visited,post = set(),[]
    def dfs(v,p):
        visited.add(v)
        kids = [(j,w) for j,w in adj[v] if w != p]
        for j,w in kids:
            dfs(w,v)
        post.append((v,kids))
    for v in V:
        if v not in visited:
            dfs(v,-1)
    def fits(D):
        rem = [0]*15
        for v,kids in post:
            r = 10-(v == mark)
            for j,w in kids:
                costs = (12-m if v >= 7 else m-1 for m in D[j])
                r -= min((z for z in costs if 11-z <= rem[w]),default=100)
            if r < 0:
                return False
            rem[v] = r
        return True
    if fits(dom):
        dom = [{m for m in d if fits(dom[:j]+[{m}]+dom[j+1:])} for j,d in enumerate(dom)]
        return mark,E,dom,[m&d for m,d in zip(M,dom)],[
            {U for U in p if size(U) in d} for p,d in zip(P,dom)]

cases = []
for a,b,c in combinations_with_replacement(range(1,10),3):
    if a+b+c != 15:
        continue
    for i,A in enumerate(parts[a]):
        for j,B in enumerate(parts[b]):
            if a == b and j < i:
                continue
            for h,C in enumerate(parts[c]):
                if b == c and h < j:
                    continue
                case = screen((A,B,C))
                if case:
                    cases.append(case)
assert len(cases) == 47
print("Joint SAT instances: all 47 surviving marked forests, four matching gates.",flush=True)

def build(mark,E,dom,M,P):
    pool = IDPool()
    var = pool.id
    F = []
    def card(lits,bound,mode="equals",cond=()):
        ls = list(lits)
        if mode == "equals" and (bound == 0 or bound == len(ls)):
            F.extend([*cond, z if bound else -z] for z in ls)
        else:
            enc = getattr(CardEnc,mode)(ls,bound=bound,vpool=pool,encoding=EncType.seqcounter)
            F.extend([*cond,*cl] for cl in enc.clauses)
    A = {(u,v):var() for u in V for v in V if u != v and not (u>=7>v)}
    g = [var() for _ in V]
    nb = [set() for _ in V]
    for u,v in E:
        nb[u].add(v)
        nb[v].add(u)
    for v in V:
        gates = [A[v,y] for y in Y] if v<7 else [A[x,v] for x in X]
        F.extend([-z,g[v]] for z in gates)
        F.append([-g[v],*gates])
        card(gates,1,"atmost")
        shore = X if v<7 else Y
        row = [A[v,w] for w in shore if w!=v]
        col = [A[w,v] for w in shore if w!=v]
        tight,slack = (row,col) if v<7 else (col,row)
        card(tight+[g[v]],3)
        card(slack,4+(v==mark)-len(nb[v]))
    card(g[:7],4)
    card(g[7:],4)

    # Exact intact expansion for every pure subset, in both directions.
    # In the gate direction, each surviving gate contributes a distinct
    # external neighbor because the gates are a matching.
    for shore in (X,Y):
        for t in range(1,len(shore)+1):
            for U in combinations(shore,t):
                W = tuple(sorted(set(shore)-set(U)))
                r = len(set().union(*(nb[v] for v in U)))
                def internal(w,v,incoming):
                    return A[w,v] if incoming == (shore == X) else A[v,w]
                if r < 3:
                    if len(W) < 3-r:
                        F.append([])
                    else:
                        for Z in combinations(W,2-r):
                            F.append([internal(w,v,True) for w in W if w not in Z for v in U])
                if t == 1:
                    continue
                for a in range(min(2,len(W))+1):
                    for Z in combinations(W,a):
                        arcs = [internal(w,v,False) for w in W if w not in Z for v in U]
                        for B in combinations(U,min(t,2-a)):
                            F.append(arcs+[g[v] for v in U if v not in B])

    true = var()
    F.append([true])
    def thresholds(lits):
        n = len(lits)
        prev = [true]+[-true]*n
        for i,z in enumerate(lits,1):
            cur = [true]+[-true]*n
            for j in range(1,i+1):
                x,y,w = prev[j],prev[j-1],var()
                cur[j] = w
                F.extend(([-x,w],[-y,-z,w],[-w,x,y],[-w,x,z]))
            prev = cur
        return prev+[-true]
    def allowed_sizes(T,D,cond=()):
        for m in range(16):
            if m not in D:
                F.append([*cond,-T[m],T[m+1]])
    L,S,R = ([[var() for _ in V] for _ in E] for _ in range(3))
    mix = [var() for _ in E]
    F.append(mix[:])
    for j,(u,v) in enumerate(E):
        l,s,r = L[j],S[j],R[j]
        for w in V:
            F.extend(([l[w],s[w],r[w]],[-l[w],-s[w]],[-l[w],-r[w]],[-s[w],-r[w]]))
        F.extend(([l[u]],[r[v]]))
        card(s,2)
        T = thresholds(l)
        allowed_sizes(T,dom[j])
        allowed_sizes(T,M[j],[-mix[j]])
        for i,(a,b) in enumerate(E):
            if i != j:
                F.append([-l[a],-r[b]])
            if i < j and a == u:
                F.extend([-r[w],-R[i][w]] for w in V)
            if i < j and b == v:
                F.extend([-l[w],-L[i][w]] for w in V)
        for (a,b),z in A.items():
            F.append([-z,-l[a],-r[b]])
            if a<7<=b:
                F.append([-mix[j],-z,l[a],r[b]])

        # A mixed cut uses >=3-|SX| gates out of LX and >=3-|SY|
        # into RY by intact expansion. These gate sets are disjoint,
        # and their lower bounds sum to four, so both counts are exact.
        for active,shore in ((l,X),(r,Y)):
            F.append([-mix[j]]+[active[w] for w in shore])
            occ = []
            for w in shore:
                z = var()
                F.extend(([-z,g[w]],[-z,active[w]],[-g[w],-active[w],z]))
                occ.append(z)
            card(occ+[s[w] for w in shore],3,cond=[-mix[j]])

        choices = [mix[j]]
        for U in sorted(P[j]):
            z = var()
            choices.append(z)
            side = l if U>>7 else r
            for w in V:
                F.append([-z,side[w] if (U>>w)&1 else -side[w]])
        F.append(choices)
    return F,A

deletions = [sum(1<<v for v in s) for t in range(3) for s in combinations(V,t)]
assert len(deletions)==121
def reach(rows,v,alive):
    seen = frontier = 1<<v
    while frontier:
        nb = 0
        for u in bits(frontier):
            nb |= rows[u]
        frontier = nb & alive & ~seen
        seen |= frontier
    return seen

def inspect(pos,A,E):
    edges = list(E)+[e for e,z in A.items() if z in pos]
    rows = [0]*15
    for u,v in edges:
        rows[u] |= 1<<v
    assert len(edges) == 53 and len(set(edges)) == 53
    assert all((rows[v].bit_count(),sum((r>>v)&1 for r in rows)) != (3,3) for v in V)
    cuts = set()
    for s in deletions:
        alive = ALL^s
        for v in bits(alive):
            l = reach(rows,v,alive)
            if l != alive:
                r = alive^l
                cl = tuple(sorted(A[u,w] for u in bits(l) for w in bits(r) if (u,w) in A))
                assert not pos.intersection(cl)
                cuts.add(cl)
    if cuts:
        return cuts
    blockers = {}
    for u,v in sorted(edges):
        rows[u] ^= 1<<v
        for s in deletions:
            if s & ((1<<u)|(1<<v)):
                continue
            l = reach(rows,u,ALL^s)
            if not l & (1<<v):
                blockers[u,v] = tuple(bits(s))
                break
        rows[u] ^= 1<<v
    assert len(blockers)==53
    print("CERTIFIED: 121/121 intact, 53/53 critical, zero (3,3)")
    print("adjacency:",[list(bits(r)) for r in rows])
    print("blockers:",blockers,flush=True)
    return set()

counts = Counter()
unknown = []
hist = Counter()
started = monotonic()
for i,case in enumerate(cases):
    mark,E,dom,M,P = case
    F,A = build(*case)
    # Compact rebuildable name: exceptional X index; eight heavy-neighbor
    # masks in order of Y. No forest or gate type is sampled.
    name = (mark,tuple(sum(1<<v for u,v in E if u==y) for y in Y))
    bad = 0
    with Solver(name="g4",bootstrap_with=F) as solver:
        timer = Timer(3.2,solver.interrupt)
        timer.start()
        try:
            while True:
                ans = solver.solve_limited(expect_interrupt=True)
                if ans is not True:
                    break
                pos = {z for z in solver.get_model() if z>0}
                cuts = inspect(pos,A,E)
                if not cuts:
                    raise SystemExit(0)
                bad += 1
                for cl in cuts:
                    solver.add_clause(list(cl))
        finally:
            timer.cancel()
            timer.join()
    if ans is None:
        unknown.append(name)
    counts["UNKNOWN" if ans is None else "UNSAT"] += 1
    hist[bad] += 1
    if (i+1)%10==0:
        print("completed",i+1,"status",dict(counts),flush=True)
print("Joint-shore/gate SAT results:",dict(counts))
print("Intactness refinement rounds per forest:",dict(sorted(hist.items())))
print("Unresolved names (mark; Y->X masks):",unknown)
print("Elapsed seconds:",round(monotonic()-started,2))
```
