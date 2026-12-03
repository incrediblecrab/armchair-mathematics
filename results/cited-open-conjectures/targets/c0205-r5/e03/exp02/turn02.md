```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
import networkx as nx

def shapes(t):
    # Generate orbits of heavy matrices by adjacent row and column swaps.
    swaps = [(t, ((1 << t) - 1) << (i*t)) for i in range(t-1)]
    swaps += [(1, sum(1 << (i*t+j) for i in range(t))) for j in range(t-1)]
    seen = bytearray(1 << (t*t))
    reps = []
    for h in range(len(seen)):
        if seen[h]:
            continue
        reps.append(h)
        seen[h] = 1
        stack = [h]
        while stack:
            a = stack.pop()
            for d, m in swaps:
                x = (a ^ (a >> d)) & m
                b = a ^ x ^ (x << d)
                if not seen[b]:
                    seen[b] = 1
                    stack.append(b)
    assert sum(seen) == len(seen)
    return sorted(reps, key=int.bit_count)

def audit(rows):
    n = len(rows)
    V = range(n)
    full = (1 << n) - 1
    arcs = [(u,v) for u in V for v in V if rows[u] >> v & 1]
    cert = {}
    checks = 0

    def reachable(u, alive, omit=None):
        seen = frontier = 1 << u
        while frontier:
            b = frontier & -frontier
            frontier ^= b
            i = b.bit_length() - 1
            r = rows[i]
            if omit and i == omit[0]:
                r &= ~(1 << omit[1])
            new = r & alive & ~seen
            frontier |= new
            seen |= new
        return seen

    for d in range(3):
        for S in combinations(V,d):
            alive = full ^ sum(1 << v for v in S)
            assert all(reachable(u,alive) == alive for u in V if alive >> u & 1)
            checks += 1
            for e in arcs:
                u,v = e
                if e in cert or u in S or v in S:
                    continue
                P = reachable(u,alive,e)
                if not P >> v & 1:
                    cert[e] = (S,P)
    return checks, sorted(set(arcs)-cert.keys())

def search(t):
    start = monotonic()
    n = 2*t+1
    V = range(n)
    A = range(1,t+1)
    B = range(t+1,n)
    od = [3 + (u in B) for u in V]
    ind = [3 + (v in A) for v in V]
    L = {(u,v): 1+u*n+v for u in V for v in V if u != v and not (u in B and v in A)}
    shores = [(P, tuple(v for v in V if v not in P))
              for size in range(1,n-2) for P in combinations(V,size)]
    reps = shapes(t)
    best = n*n
    example = None
    status = Counter()
    unknown = []
    for idx,mask in enumerate(reps):
        if monotonic()-start > 225:
            print("time stop before shape",idx,"of",len(reps),flush=True)
            break
        H = {(u,v) for u in B for v in A if mask >> ((u-t-1)*t+v-1) & 1}
        clauses = []
        def degree(xs,d):
            if d < 0 or d > len(xs):
                clauses.append([])
            else:
                clauses.extend(list(c) for c in combinations(xs,len(xs)-d+1))
                clauses.extend([-v for v in c] for c in combinations(xs,d+1))
        for i in V:
            degree([x for (u,v),x in L.items() if u==i],od[i]-sum(u==i for u,v in H))
            degree([x for (u,v),x in L.items() if v==i],ind[i]-sum(v==i for u,v in H))
        if [] in clauses:
            status["degree impossible"] += 1
            continue

        # Independent shore encoding: |N+(P)| >= 3. A heavy arc u->v is
        # critical iff some tight P contains u and sends only that arc to v.
        top = n*n
        ws = {e: [] for e in H}
        for P,outside in shores:
            hits = {v: [u for u in P if (u,v) in H] for v in outside}
            fixed = sum(bool(h) for h in hits.values())
            if fixed > 3:
                continue
            targets = []
            possible = []
            for v in outside:
                xs = [L[u,v] for u in P if (u,v) in L]
                if hits[v]:
                    if len(hits[v]) == 1:
                        possible.append(((hits[v][0],v),xs))
                elif len(xs) == 1:
                    targets.append(xs[0])
                elif xs:
                    top += 1
                    y = top
                    clauses.append([-y]+xs)
                    clauses.extend([-x,y] for x in xs)
                    targets.append(y)
            need = 3-fixed
            if len(targets) < need:
                clauses.append([])
                break
            if need:
                clauses.extend(list(c) for c in combinations(targets,len(targets)-need+1))
            if possible and 2 <= len(P) <= n-4:
                top += 1
                tight = top
                clauses.extend([-tight]+[-x for x in c] for c in combinations(targets,need+1))
                for e,xs in possible:
                    if not xs:
                        ws[e].append(tight)
                    else:
                        top += 1
                        w = top
                        ws[e].append(w)
                        clauses.append([-w,tight])
                        clauses.extend([-w,-x] for x in xs)
        if [] in clauses:
            status["expansion impossible"] += 1
            continue
        bad = []
        for e,w in ws.items():
            top += 1
            bad.append(top)
            clauses.append([top]+w)

        with Solver(name="g4",bootstrap_with=clauses) as sol:
            while best:
                b = min(best-1,len(bad))
                for c in combinations(bad,b+1):
                    sol.add_clause([-x for x in c])
                sol.conf_budget(40000)
                sat = sol.solve_limited()
                if sat is None:
                    unknown.append((mask,b))
                    break
                if not sat:
                    status["cannot improve incumbent"] += 1
                    break
                pos = set(sol.get_model())
                edges = H | {e for e,x in L.items() if x in pos}
                rows = tuple(sum(1 << v for a,v in edges if a==u) for u in V)
                assert [r.bit_count() for r in rows] == od
                assert [sum(r >> v & 1 for r in rows) for v in V] == ind
                checks,disp = audit(rows)
                assert len(disp) <= b and set(disp) <= H
                best = len(disp)
                example = rows,checks,disp
                print("order",n,"new dispensable count",best,"heavy count",len(H),flush=True)
        if best == 0:
            break
    print("order",n,"processed",sum(status.values())+len(unknown),"of",len(reps),
          "status",dict(status),"unknown",unknown,"best",best,
          "seconds",round(monotonic()-start,2),flush=True)
    if example is not None:
        rows,checks,disp = example
        adj = [tuple(v for v in V if r >> v & 1) for r in rows]
        print("root 0; out-neighbors",adj,"strong deletion sets",checks,
              "critical arcs",sum(map(len,adj))-best,"dispensable",disp,flush=True)
        G = nx.DiGraph()
        G.add_edges_from((u,v) for u in V for v in adj[u])
        for u,v in disp:
            G.remove_edge(u,v)
            paths = list(nx.node_disjoint_paths(G,u,v,cutoff=3))
            interiors = [i for path in paths for i in path[1:-1]]
            assert len(paths)==3 and len(set(interiors))==len(interiors)
            print("replacements",u,v,[p[1:-1] for p in paths],flush=True)
            G.add_edge(u,v)

search(3)
search(4)
```
