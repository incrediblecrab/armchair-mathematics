```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

V = tuple(range(11))
A, B = V[:5], V[5:]
U = (1 << 11) - 1
def mask(xs):
    return sum(1 << x for x in xs)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

vs = [tuple(bits(m)) for m in range(U+1)]
seps = [mask(t) for d in (0,1,2) for t in combinations(V,d)]
Hedges = [(u,v) for u in B for v in A]
edges = Hedges + [(u,v) for P in (A,B) for u in P for v in P if u != v]
index = {e:i for i,e in enumerate(edges)}
H = (1 << 30) - 1
row = [mask(i for i,e in enumerate(edges) if e[0] == u) for u in V]
col = [mask(i for i,e in enumerate(edges) if e[1] == u) for u in V]
to = [[mask(index[u,v] for v in vs[y] if (u,v) in index)
       for y in range(U+1)] for u in V]
assert len(edges) == 80 and len(seps) == 67

def cuts_for(F):
    cuts = set()
    for s in seps:
        if s.bit_count() != 2:
            continue
        r = U ^ s
        x = (r-1) & r
        while x:
            y = r ^ x
            if not any((x >> u) & (y >> v) & 1 for u,v in F):
                cuts.add(sum(to[u][y] for u in vs[x]))
            x = (x-1) & r
    return sorted(cuts, key=lambda m: (m.bit_count(),m))

def reach(g,u,live):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        new = g[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def inspect(g,F,mark):
    arcs = [(u,v) for u in V for v in vs[g[u]]]
    assert len(arcs) == 39 and all(u != v for u,v in arcs)
    assert {(u,v) for u,v in arcs if u in A and v in B} == set(F)
    assert [g[u].bit_count() for u in V] == [3]*5+[4]*6
    assert [sum(j == v for _,j in arcs) for v in V] == [
        4+(v == mark) if v in A else 3 for v in V]
    heavy = set(arcs).intersection(Hedges)
    assert len(heavy) == 10
    tree = [0]*11
    for u,v in heavy:
        tree[u] |= 1 << v
        tree[v] |= 1 << u
    assert reach(tree,0,U) == U
    for s in seps:
        live = U ^ s
        assert all(reach(g,u,live) == live for u in vs[live])
    W = {}
    for u,v in arcs:
        g[u] ^= 1 << v
        for s in seps:
            if (s >> u | s >> v) & 1:
                continue
            x = reach(g,u,U ^ s)
            if not (x >> v & 1):
                y = U ^ (x | s)
                assert not any(g[i] & y for i in vs[x])
                W[u,v] = (x,s,y)
                break
        g[u] ^= 1 << v
    assert set(arcs)-heavy <= W.keys()
    return len(heavy.intersection(W)), W, sorted(heavy-W.keys())

shapes = [
    ("4K2", [(0,5),(1,6),(2,7),(3,8)], [0,4]),
    ("P4+K2", [(0,5),(0,6),(1,6),(2,7)], [0,1,2,3]),
    ("P3(A)+2K2", [(0,5),(0,6),(1,7),(2,8)], [0,1,3]),
    ("P3(B)+2K2", [(0,5),(1,5),(2,6),(3,7)], [0,2,4])]

def ls(m):
    return [i+1 for i in bits(m)]
def equal_small(m,d):
    L = ls(m)
    return ([[-i for i in t] for t in combinations(L,d+1)] +
            [list(t) for t in combinations(L,len(L)-d+1)])

def run_shard(F,mark,cuts):
    groups = []
    for u in V:
        groups.append((row[u], (3 if u in A else 4)-sum(i==u for i,j in F)))
        groups.append((col[u], (4+(u==mark) if u in A else 3)-sum(j==u for i,j in F)))
    cnf = [clause for m,d in groups for clause in equal_small(m,d)]
    # Every two-deletion cut is crossed. Cuts with a fixed F arc are tautologies.
    cnf.extend(ls(c) for c in cuts)
    # The margins already force ten heavy edges, so connectedness suffices.
    for t in range(1,1<<10):
        cnf.append([i+1 for i,(u,v) in enumerate(Hedges) if (t>>u ^ t>>v)&1])

    # Independent witness encoding: no fragment disjointness, mixed-cut
    # condition, automorphism clauses, or inferred forced arcs.
    # miss[i] may excuse selected edge i from having a sole-crossing cut.
    misses = list(range(81,111))
    top = 110
    W = [[] for _ in Hedges]
    empty_star = {}
    for c in cuts:
        possible = c & H
        if not possible:
            continue
        for g,d in groups:
            deficit = d - (g & ~c).bit_count()
            if deficit > 1:
                possible = 0
                break
            if deficit == 1:
                possible &= g
                if not possible:
                    break
        if not possible:
            continue
        stars = [c & r for r in row if c & r]
        for i in bits(possible):
            top += 1
            w = top
            W[i].append(w)
            cnf.append([-w,i+1])
            for star in stars:
                forbid = star & ~(1<<i)
                if not forbid:
                    continue
                if forbid not in empty_star:
                    if forbid & (forbid-1) == 0:
                        empty_star[forbid] = -forbid.bit_length()
                    else:
                        top += 1
                        empty_star[forbid] = top
                        cnf.extend([-top,-j] for j in ls(forbid))
                cnf.append([-w,empty_star[forbid]])
    for i,ws in enumerate(W):
        cnf.append([-(i+1),misses[i]]+ws)
        cnf.append([-misses[i],i+1])

    low, high, best = -1, 10, None
    tests = []
    with ITotalizer(lits=misses,ubound=10,top_id=top) as tot:
        cnf.extend(tot.cnf.clauses)
        with Solver(name="cadical195",bootstrap_with=cnf) as sol:
            start = monotonic()
            def query(target,seconds):
                nonlocal low,high,best
                end = min(start+17,monotonic()+seconds)
                while monotonic()<end:
                    sol.conf_budget(600)
                    ans = sol.solve_limited(assumptions=[-tot.rhs[10-target]])
                    if ans is None:
                        continue
                    if not ans:
                        high = min(high,target-1)
                        tests.append((target,"UNSAT"))
                        return
                    m = set(sol.get_model())
                    g = [0]*11
                    for u,v in F:
                        g[u] |= 1<<v
                    for i,(u,v) in enumerate(edges):
                        if i+1 in m:
                            g[u] |= 1<<v
                    score,cert,rem = inspect(g,F,mark)
                    assert target <= score <= high
                    if score > low:
                        low,best = score,(tuple(g),rem)
                    tests.append((target,"SAT",score))
                    if score == 10:
                        print("COUNTEREXAMPLE",F,mark,g,cert,flush=True)
                    return
                tests.append((target,"UNKNOWN"))
            query(0,3)
            query(10,8)
            pending = set(range(1,10))
            while low < high and monotonic() < start+17:
                candidates = sorted(t for t in pending if low < t <= high)
                if not candidates:
                    break
                t = candidates[len(candidates)//2]
                pending.remove(t)
                query(t,4)
    print(" mark",mark,"bounds on max jointly critical heavy arcs",(low,high),
          "tests",tests,"best (outmasks, removable arcs)",best,flush=True)
    return low, high

for name,F,reps in shapes:
    C = cuts_for(F)
    print(name,"distinct nontrivial cut clauses",len(C),flush=True)
    res = [run_shard(F,v,C) for v in reps]
    print(name,"bounds over mark placements",
          (max(l for l,h in res),max(h for l,h in res)),flush=True)
```
