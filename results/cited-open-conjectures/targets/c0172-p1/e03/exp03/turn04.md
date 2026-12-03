```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pysat.solvers import Solver

def edge(u, v):
    return (u,v) if u < v else (v,u)

def face_edges(f):
    return [edge(v,f[(i+1) % len(f)]) for i,v in enumerate(f)]

def incidence(faces):
    I = defaultdict(list)
    for i,f in enumerate(faces):
        for e in face_edges(f):
            I[e].append(i)
    assert all(len(fs) == 2 for fs in I.values())
    return I

def stack_faces(n):
    F = set(combinations(range(4),3))
    for z in range(4,n):
        f = tuple(range(z-3,z))
        F.remove(f)
        F.update((u,v,z) for u,v in combinations(f,2))
    return sorted(F)

def dual_paths(D, source, target):
    def visit(f, visited, cut):
        if f == target:
            yield tuple(cut)
            return
        for g,e in D[f]:
            if g not in visited:
                visited.add(g)
                cut.append(e)
                yield from visit(g,visited,cut)
                cut.pop()
                visited.remove(g)
    yield from visit(source,{source},[])

def Nfrom(n, E):
    N = [set() for _ in range(n)]
    for v,w in E:
        N[v].add(w)
        N[w].add(v)
    return N

@lru_cache(None)
def masks(k):
    return [m for m in range(16) if (m == 0) == (k == 0) and m.bit_count() <= k]

@lru_cache(None)
def star_implies(shared, old_only, final_only):
    old_t, new_t = min(3,shared+old_only), min(3,shared+final_only)
    return all((i|f).bit_count() < new_t or (i|o).bit_count() >= old_t
               for i,o,f in product(masks(shared), masks(old_only), masks(final_only)))

def lit(v,c):
    return 4*v+c+1

def init(sol,n):
    for v in range(n):
        sol.add_clause([lit(v,c) for c in range(4)])
        for c,d in combinations(range(4),2):
            sol.add_clause([-lit(v,c),-lit(v,d)])

def bad_vertex(N,c):
    return next((v for v,U in enumerate(N)
                 if len({c[w] for w in U}) < min(3,len(U))),None)

def direct_unsat(N):
    # Independent unrestricted encoding: explicit indicators for colors seen.
    n = len(N)
    with Solver(name="m22") as sol:
        init(sol,n)
        for v,U in enumerate(N):
            seen = [4*n+lit(v,c) for c in range(4)]
            for c,h in enumerate(seen):
                sol.add_clause([-h]+[lit(w,c) for w in U])
                for w in U:
                    sol.add_clause([h,-lit(w,c)])
            for forbidden_absent in combinations(seen,5-min(3,len(U))):
                sol.add_clause(list(forbidden_absent))
        return not sol.solve()

total_routes, all_scores = Counter(), Counter()
best = {}
for n in range(4,10):
    F = stack_faces(n)
    I = incidence(F)
    routes, lengths = Counter(), set()
    for (u,v),(i,j) in sorted(I.items()):
        h, = set(F[i])-{u,v}
        k, = set(F[j])-{u,v}
        # Only two inequivalent choices of which opposite pair is the poles:
        # swapping poles and reversing the sequence of six tips are symmetries.
        for p,x,q,y in ((u,h,v,k),(h,u,k,v)):
            a,b,s,t = range(n,n+4)
            tips = (a,x,y,b,s,t)
            seed_edges = {edge(w,z) for w in (p,q) for z in tips}
            seed_edges.update([edge(a,x),edge(y,b),edge(s,t)])
            seed = Nfrom(n+4,seed_edges)
            disk = [f for z,f in enumerate(F) if z not in (i,j)]
            matched = [(w,l,r) for l,r in [(a,x),(y,b),(s,t)] for w in (p,q)]
            faces = disk+matched+[(p,b,q,s),(p,t,q,a)]
            source, target = len(faces)-2,len(faces)-1
            J = incidence(faces)
            assert n+4-len(J)+len(faces) == 2
            D = defaultdict(list)
            for e,(f,g) in J.items():
                D[f].append((g,e))
                D[g].append((f,e))
            E = set(J)
            with Solver(name="g3") as sol:
                init(sol,n+4)
                gates = {}
                def gate(U):
                    key = tuple(sorted(U))
                    if key not in gates:
                        z = 4*(n+4)+1+len(gates)
                        gates[key] = z
                        threshold = min(3,len(U))
                        if threshold:
                            for T in combinations(range(4),threshold-1):
                                sol.add_clause([-z]+[lit(w,c) for w in key
                                                     for c in range(4) if c not in T])
                    return gates[key]
                for cut in dual_paths(D,source,target):
                    # Contracting this dual path merges the two gaps and its
                    # intermediate triangles into one outer face. No other
                    # face changes. Test the final graph, even if core tests fail.
                    route = "bypass disk" if any(z in cut[0] for z in (s,t)) else "through disk"
                    N = Nfrom(n+4,E.difference(cut))
                    assert sum(map(len,N)) == 2*(len(E)-len(cut))
                    forced = {v:star_implies(len(seed[v]&N[v]),len(seed[v]-N[v]),len(N[v]-seed[v]))
                              for v in (*tips,p,q)}
                    score = sum(forced[v] for v in tips) + int(forced[p] or forced[q])
                    gates_now = [gate(U) for U in N]
                    if not sol.solve(assumptions=gates_now):
                        assert direct_unsat(N)
                        print("ZERO: six-tip seed, stack order/deletion/p-r1-q-r2/cut:",
                              n,(u,v),(p,x,q,y),cut,"final edges:",sorted(E.difference(cut)),
                              flush=True)
                        raise SystemExit
                    pos = set(sol.get_model())
                    c = tuple(next(d for d in range(4) if lit(w,d) in pos) for w in range(n+4))
                    assert bad_vertex(N,c) is None and score < 7
                    if route not in best or score > best[route][0]:
                        best[route] = (score,n,(u,v),(p,x,q,y),cut,c)
                    routes[route] += 1
                    all_scores[route,score] += 1
                    lengths.add(len(cut))
    total_routes.update(routes)
    print("order; cuts by route; range of dual-path lengths:", n,sorted(routes.items()),
          (min(lengths),max(lengths)),flush=True)
print("totals:", sorted(total_routes.items()))
print("number of individually implied tests of the better seven-test seed core:",sorted(all_scores.items()))
print("best retained cores and verified witnesses:",best)
```
