```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import threading, time
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Quotient a reversal-invariant tree by the involution. Its unique fixed
# edge becomes the root; every other edge orbit is a parent-child pair.
@lru_cache(None)
def trees(n):
    def form(g, x, p):
        return tuple(sorted(form(g, y, x) for y in g[x] if y != p))
    shapes = {form(g, x, None) for g in nx.nonisomorphic_trees(n) for x in g}
    out = []
    for shape in sorted(shapes):
        par = []
        def visit(t, p):
            i = len(par)
            par.append(p)
            for c in t:
                visit(c, i)
        visit(shape, -1)
        if max(1 + par.count(i) for i in range(n)) <= 4:
            out.append(tuple(par))
    return out

# A tail leaf has three nonheavy outneighbors, all of type Q=(4,3).
# For |X|=2 they fill (X union S)-{tail}, leaving the other X vertex
# unable to send four arcs. For |X|=3 they occupy >=3 of four positions.
# Neither other X vertex can be P: it has at most one light arc and at
# most one other available non-Q destination. Both therefore send to
# every other vertex of X union S. Neither can be a terminal: with a Q
# tail that terminal would have heavy degree zero; with a terminal tail
# the required terminal-to-tail arc reverses to a second heavy tail arc.
# Thus both are Q. Their identical heavy neighborhoods have size one
# (nonzero degree, no four-cycle), at a head different from the cut head.
def packing_possible(pa, pb):
    a = len(pa)
    p = list(pa) + [x+a if x >= 0 else -1 for x in pb]
    leaves = [i for i in range(10) if i not in p]
    groups = {j: [i for i in leaves if p[i] == j] for j in {p[i] for i in leaves}}
    domains = {i: [frozenset((i,x,y)) for j,g in groups.items() if j != p[i]
                   for x,y in combinations(g,2)] for i in leaves}
    # A component with v quotient vertices has budget surplus 14-2v
    # across both polarities. Reversal pairs the leaf losses. A size-3
    # X costs one unit per polarity; any larger X costs at least two.
    def go(t, budgets, used):
        if t == len(leaves):
            return True
        i = leaves[t]
        c = int(i >= a)
        for side in domains[i] + [None]:
            cost = 1 if side else 2
            if budgets[c] < cost or (side and used.get(p[i], frozenset()) & side):
                continue
            b = budgets.copy()
            b[c] -= cost
            u = used.copy()
            if side:
                u[p[i]] = u.get(p[i], frozenset()) | side
            if go(t+1, b, u):
                return True
        return False
    return go(0, [7-a, 7-len(pb)], {})

shape_counts = Counter()
survivors = []
# Each tree has at least one leaf pair, hence v<=6 by its own budget.
for a in (4,5,6):
    for pa in trees(a):
        for pb in trees(10-a):
            shape_counts[a, "tested"] += 1
            if packing_possible(pa,pb):
                shape_counts[a, "pass"] += 1
                survivors.append((pa,pb))
print("rooted quotient shape pairs:", sorted(shape_counts.items()), flush=True)
print("packing survivors:", survivors, flush=True)
path = (-1,0,1,2,3)
assert survivors == [(path,path)]

# In each surviving component the leaf loss is exactly two per polarity.
# Every internal endpoint attains its union bound: its two incident sides
# partition all vertices except itself and its two nonheavy neighbors.
# From the leaf inward, the cut for q_i -> p_parent has |X|=4,5,6,7.
# At either root its fixed edge has |X|=|Y|=8. Its sides reverse to
# each other: at the root they are the complements of partner sets
# (the nonfixed incident side, the two nonheavy neighbors, and the root).
def instance(term):
    term = set(term)
    I = range(10)
    O = [i for i in I if i not in term]
    p = [i if i in term else 10+O.index(i) for i in I]
    V = range(18)
    tau = [0]*18
    for i in I:
        tau[i],tau[p[i]] = p[i],i
    parent = [0,0,1,2,3,5,5,6,7,8]
    pool = IDPool()
    fresh = pool.id
    C = []
    T = fresh()
    C.append([T])
    def add(*ls):
        if T in ls:
            return
        s = set(ls)-{-T}
        if not any(-l in s for l in s):
            C.append(sorted(s))
    def eq(ls,k):
        ls = list(ls)
        k -= ls.count(T)
        ls = [l for l in ls if abs(l)!=T]
        if k<0 or k>len(ls):
            C.append([])
        elif k==0 or k==len(ls):
            for l in ls:
                add(l if k else -l)
        else:
            C.extend(CardEnc.equals(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)

    G = {}
    H = set()
    for i,j in enumerate(parent):
        H.update(((i,p[j]),(j,p[i])))
    assert len(H)==18 and all(i!=j for i,j in H)
    G.update(dict.fromkeys(H,T))
    N = {}
    for i in I:
        for j in O:
            if i==j:
                continue
            l = N[i,j] = fresh()
            G[i,j] = G[p[j],p[i]] = l
        eq((l for (u,v),l in N.items() if u==i),4-sum(u==i for u,v in H))

    A = {i:(T if i==0 else -T if i==5 else fresh()) for i in O}
    L = {}
    for i,j in combinations(O,2):
        l = L[i,j] = fresh()
        G[p[i],j] = G[p[j],i] = l
        add(-l,A[i],A[j])
        add(-l,-A[i],-A[j])
    eq(L.values(),1)
    for j in O:
        eq([l for (u,v),l in N.items() if v==j]+[l for ij,l in L.items() if j in ij],3)

    X,Y,S = {},{},{}
    x0 = [-T]*18
    for i in O:
        x0[i],x0[p[i]] = A[i],-A[i]
    for i in I:
        if i==0:
            x = x0
            y = [x[tau[z]] for z in V]
            s = [T if z in term else -T for z in V]
        else:
            x = [fresh() for z in V]
            y = [x[tau[z]] for z in V] if i==5 else [fresh() for z in V]
            s = [fresh() for z in V]
            for z in V:
                add(x[z],y[z],s[z])
                add(-x[z],-y[z])
                add(-x[z],-s[z])
                add(-y[z],-s[z])
            eq(s,2)
            eq(x,8-(i%5))
        j = parent[i]
        add(x[i])
        add(y[p[j]])
        for (u,v),l in G.items():
            if (u,v)!=(i,p[j]):
                add(-l,-x[u],-y[v])
        X[i],Y[i],S[i] = x,y,s

    for i in I:
        if i%5==4:
            continue
        for z in V:
            b,c = Y[i][z], X[i+1][tau[z]]
            add(-b,-c)
            if z==i:
                add(-b)
                add(-c)
            else:
                neutral = N.get((i,z),-T)
                add(-neutral,-b)
                add(-neutral,-c)
                add(neutral,b,c)
    return C,A,G,H,S,p,tau,T

def failing_cut(E,deleted):
    verts = set(range(18))-set(deleted)
    r = min(verts)
    for reverse in (False,True):
        seen = {r}
        while True:
            new = seen | {v for a,b in E for u,v in [(b,a) if reverse else (a,b)]
                          if u in seen and v in verts}
            if new==seen:
                break
            seen = new
        if seen!=verts:
            return (verts-seen,seen) if reverse else (seen,verts-seen)

deletions = [()] + [(i,) for i in range(18)] + list(combinations(range(18),2))
stats = Counter()
joint = []
unfinished = []
deadline = time.monotonic()+245
def solve_timed(sol,assumptions,seconds):
    timer = threading.Timer(seconds,sol.interrupt)
    timer.start()
    try:
        return sol.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        sol.clear_interrupt()

# Paths rooted at their fixed edge have no nonidentity rooted automorphism.
# The planted root distinguishes the two paths. Terminals are interchangeable.
for term in combinations((1,2,3,4,6,7,8,9),2):
    if time.monotonic()>deadline-2:
        unfinished.append((term,"not started"))
        continue
    C,A,G,H,S,p,tau,T = instance(term)
    end = min(deadline,time.monotonic()+8)
    with Solver(name="g4",bootstrap_with=C) as sol:
        while True:
            if end-time.monotonic()<0.05:
                unfinished.append((term,"placement budget"))
                break
            ans = solve_timed(sol,[],end-time.monotonic())
            if ans is None:
                unfinished.append((term,"interrupted"))
                break
            if not ans:
                stats["placements exhausted"] += 1
                break
            M = set(sol.get_model())
            mask = tuple(i for i,l in A.items() if l in M)
            assumptions = [l if i in mask else -l for i,l in A.items() if abs(l)!=T]
            joint.append((term,mask))
            while True:
                E = {e for e,l in G.items() if l in M}
                bad = []
                for d in deletions:
                    cut = failing_cut(E,d)
                    if cut:
                        U,W = cut
                        bad.append(tuple(sorted({l for (u,v),l in G.items() if u in U and v in W})))
                if not bad:
                    assert len(E)==64
                    assert all((sum(u==z for u,v in E),sum(v==z for u,v in E)) in
                               ((3,4),(4,3),(4,4)) for z in range(18))
                    cert = {}
                    for e in sorted(E):
                        cert[e] = next(d for d in deletions if failing_cut(E-{e},d))
                    print("COUNTEREXAMPLE term, A-Q, partner p:",term,mask,p,flush=True)
                    print("arcs:",sorted(E),"SC deletions:",len(deletions),flush=True)
                    print("critical deletion for each arc:",cert,flush=True)
                    raise SystemExit
                # Guard by this role placement so exclusion does not interfere
                # with counting raw joint-witness orbits for other placements.
                for clause in set(bad):
                    sol.add_clause([-l for l in assumptions]+list(clause))
                if end-time.monotonic()<0.05:
                    ans = None
                else:
                    ans = solve_timed(sol,assumptions,end-time.monotonic())
                if ans is not True:
                    if ans is None:
                        unfinished.append((term,mask,"connectivity interrupted"))
                    else:
                        stats["joint orbits without strong completion"] += 1
                    break
                M = set(sol.get_model())
            sol.add_clause([-l for l in assumptions])
print("exact joint-witness orbits found:",len(joint),joint,flush=True)
print("status:",dict(stats),"unfinished:",unfinished,flush=True)
```
