```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

def adjacency(n, E):
    out, inc = [set() for _ in range(n)], [set() for _ in range(n)]
    for u, v in E:
        out[u].add(v)
        inc[v].add(u)
    return out, inc

def reach(adj, root, live):
    seen, todo = {root}, [root]
    while todo:
        for v in (adj[todo.pop()] & live) - seen:
            seen.add(v)
            todo.append(v)
    return seen

def deletions(n):
    return [s for k in range(3) for s in combinations(range(n), k)]

def check(n, E, export=False):
    out, inc = adjacency(n, E)
    V = set(range(n))
    checks = []
    for s in deletions(n):
        live = V.difference(s)
        root = min(live)
        f, r = reach(out, root, live), reach(inc, root, live)
        if f != live or r != live:
            return False
        if export:
            checks.append((s, root, sum(1 << v for v in f), sum(1 << v for v in r)))
    return checks if export else True

def witness(n, E, e):
    u, v = e
    out, _ = adjacency(n, E - {e})
    for s in deletions(n):
        if u not in s and v not in s:
            f = reach(out, u, set(range(n)).difference(s))
            if v not in f:
                return (u, v, s, sum(1 << x for x in f))
    return None

def export_union(n, P):
    T = set(range(3))
    triangle = {(i, j) for i in T for j in T if i != j}
    assert check(n, P)
    assert all(witness(n, P, e) is not None for e in P - triangle)
    N = 3 + 4*(n-3)
    E = set()
    for c in range(4):
        def label(i):
            return i if i < 3 else i + c*(n-3)
        E.update((label(i), label(j)) for i, j in P)
    for e in sorted(triangle):
        if check(N, E - {e}):
            E.remove(e)
    checks = check(N, E, True)
    out, inc = adjacency(N, E)
    degrees = [(len(inc[i]), len(out[i])) for i in range(N)]
    witnesses = [witness(N, E, e) for e in sorted(E)]
    assert checks and (3, 3) not in degrees and None not in witnesses
    print("PIECE", n, sorted(P))
    print("UNION", N, sorted(E))
    print("DEGREES (in,out) in vertex order", degrees)
    print("REACHABILITY (deleted,root,forward mask,reverse mask)", checks)
    print("CRITICALITY (tail,head,deleted,forward mask from tail without arc)", witnesses)

def search(n):
    V, I = tuple(range(n)), tuple(range(3, n))
    edges = [(u, v) for u in V for v in V if u != v]
    sol = Solver(name="glucose4")
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    add = sol.add_clause
    A = {e: var() for e in edges}
    for (u, v), lit in A.items():
        if max(u, v) < 3:
            add([lit])

    def atleast(lits, k, guard=()):
        for C in combinations(lits, len(lits)-k+1):
            add([*guard, *C])

    def atmost(lits, k, guard=()):
        for C in combinations(lits, k+1):
            add([*guard, *(-x for x in C)])

    hi = {}
    for d in (0, 1):
        for u in V:
            row = [A[(u,v) if not d else (v,u)] for v in V if v != u]
            h = hi[d,u] = var()
            atleast(row, 3)
            atleast(row, 4, [-h])
            atmost(row, 3, [h])
    for u in I:
        add([hi[0,u], hi[1,u]])

    # Lex leaders for individual color-preserving transpositions and reversal.
    def signature(p, rev):
        return ([hi[d ^ rev, p[u]] for u in V for d in (0,1)] +
                [A[(p[v],p[u]) if rev else (p[u],p[v])] for u,v in edges])
    base = signature(V, 0)
    def lex(other):
        prefix, encountered = [], set()
        for x, y in zip(base, other):
            if x == y or (y,x) in encountered:
                continue
            encountered.add((x,y))
            add(prefix + [-x,y])
            q = var()
            add(prefix + [-x,-y,q])
            add(prefix + [x,y,q])
            prefix = [-q]
    lex(signature(V, 1))
    for group in (V[:3], I):
        for u,v in combinations(group, 2):
            p = list(V)
            p[u],p[v] = p[v],p[u]
            lex(signature(p, 0))

    # A nontriangle unique crossing cannot have terminals on both sides.
    # Enumerate its terminal-free side U. Its boundary in the chosen
    # direction has <=3 vertices, and the crossing endpoint is hit only once.
    hits = {}
    def hit(d, U, v):
        key = d,U,v
        if key not in hits:
            lits = [A[(u,v) if not d else (v,u)] for u in U]
            if len(lits) == 1:
                hits[key] = lits[0]
            else:
                h = hits[key] = var()
                for x in lits:
                    add([-x,h])
                add([-h,*lits])
        return hits[key]

    options = {e: [] for e in edges if max(e) >= 3}
    for size in range(2, len(I)+1):
        for U in combinations(I, size):
            outside = [v for v in V if v not in U]
            for d in (0,1):
                tight = var()
                atmost([hit(d,U,v) for v in outside], 3, [-tight])
                for u in U:
                    rest = tuple(i for i in U if i != u)
                    for v in outside:
                        e = (v,u) if d else (u,v)
                        w = var()
                        add([-w,tight])
                        add([-w,-hit(d,rest,v)])
                        options[e].append(w)
    for (u,v), W in options.items():
        add([-A[u,v],-hi[0,u],-hi[1,v],*W])
        # Three internally disjoint two-arc replacements forbid criticality.
        for Z in combinations([i for i in V if i != u and i != v], 3):
            add([-A[u,v], *(-A[u,z] for z in Z), *(-A[z,v] for z in Z)])

    # Optional redundant accelerator, activated only for a slow order.
    # Paste six copies and prune the triangle. All terminal degrees exceed 3.
    # With a low-out, b low-in, c double-high interiors, the heavy forest
    # has <=6(a+b+2c)+5 edges, so <=a+b+2c heavy nontriangle arcs per copy.
    # Counting by tails and heads gives a>=|T->I|+q+2c and
    # b>=|I->T|+q+2c, q counting low-out -> low-in. Each attachment count
    # is >=3. For six interiors equality is forced in both inequalities.
    def paste_bounds():
        atleast([-hi[0,u] for u in I], 3)
        atleast([-hi[1,u] for u in I], 3)
        if len(I) == 6:
            for u in I:
                for v in I:
                    if u != v:
                        add([hi[0,u],hi[1,v],-A[u,v]])
            atmost([A[t,u] for t in V[:3] for u in I], 3)
            atmost([A[u,t] for t in V[:3] for u in I], 3)

    start = monotonic()
    models = cuts = 0
    strengthened = False
    while True:
        if not strengthened and monotonic()-start > 25:
            paste_bounds()
            strengthened = True
        sol.conf_budget(2000)
        res = sol.solve_limited()
        if res is None:
            continue
        if not res:
            print("ORDER", n, "UNSAT", "disconnected_models", models,
                  "lazy_cuts", cuts, "paste_bound_used", strengthened,
                  "conflicts", sol.accum_stats()["conflicts"], flush=True)
            sol.delete()
            return
        positive = {x for x in sol.get_model() if x > 0}
        E = {e for e,x in A.items() if x in positive}
        out, inc = adjacency(n, E)
        new = set()
        for s in deletions(n):
            live = set(V).difference(s)
            root = min(live)
            for d,adj in enumerate((out,inc)):
                R = reach(adj,root,live)
                if R != live:
                    new.add(tuple(sorted(A[(v,u) if d else (u,v)]
                                         for u in R for v in live-R)))
        if not new:
            print("ORDER", n, "SAT", "lazy_cuts", cuts, flush=True)
            export_union(n, E)
            sol.delete()
            return
        for C in sorted(new):
            add(list(C))
        cuts += len(new)
        models += 1

for order in (7,8,9):
    search(order)
```
