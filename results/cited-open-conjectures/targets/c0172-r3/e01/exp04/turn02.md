```python
from itertools import product, combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

# Letters 0..3 are the previous four locks. Letters 4 and 5 are
# ordinary, unguarded quadrilaterals triangulated by AC and BD.
# Seek a single rim coloring that works for BOTH caps, including the
# neighborhood tests at ordinary vertices. Failure of this stronger
# search is not an UNSAT certificate for either individual graph.
def experiment(d, n, budget):
    start = monotonic()
    m = d*n
    H = (d+1)*n
    cells, inc = [], [[] for _ in range(H)]
    fixed = [set() for _ in range(H+1)]
    def edge(a,b):
        fixed[a].add(b)
        fixed[b].add(a)
    for r in range(d+1):
        for i in range(n):
            v = r*n+i
            edge(v, r*n+(i+1)%n)
            edge(v, v-n if r else H)
    for r in range(d):
        for i in range(n):
            j = (i+1)%n
            q = (r*n+i,r*n+j,(r+1)*n+j,(r+1)*n+i)
            t = len(cells)
            cells.append(q)
            for h,v in enumerate(q):
                inc[v].append((t,4+h%2,q[(h+2)%4]))

    def T(t,k): return 1+7*t+k  # k=6 denotes "ordinary"
    def X(v,c): return 1+7*m+4*v+c
    pairs = list(combinations(range(4),2))
    def legal(k,a,b,c,e):
        if k >= 4: return True
        p,q,s,t = (a,c,b,e) if k<2 else (b,e,a,c)
        return s not in (p,q) and t not in (p,q) and (
            p==q or (s!=t)==bool(k%2))
    def one(S, xs):
        S.add_clause(xs)
        for a,b in combinations(xs,2): S.add_clause([-a,-b])

    with Solver(name='g4') as find, Solver(name='g4') as adversary:
        for t in range(m):
            for S in (find, adversary):
                one(S,[T(t,k) for k in range(6)])
                S.add_clause([-T(t,6),T(t,4),T(t,5)])
                for k in (4,5): S.add_clause([-T(t,k),T(t,6)])
        for v in range(H+1): one(find,[X(v,c) for c in range(4)])
        find.add_clause([X(H,3)])
        for i in range(n):
            find.add_clause([-X(i,3)])
            for c in range(3):
                find.add_clause([-X(i,c),-X((i+1)%n,c)])
        for c in range(3):
            find.add_clause([X(i,c) for i in range(n)])

        for t,vs in enumerate(cells):
            for cs in product(range(4),repeat=4):
                bad = [-X(v,c) for v,c in zip(vs,cs)]
                for k in range(4):
                    if not legal(k,*cs): find.add_clause([-T(t,k)]+bad)

        aux = X(H,3)
        for v in range(H):
            for P in pairs:
                outside = set(range(4))-set(P)
                clause = [X(u,c) for u in fixed[v] for c in outside]
                for t,k,u in inc[v]:
                    clause.append(-T(t,6))  # any incident lock satisfies v
                    aux += 1
                    find.add_clause([-aux,T(t,k)])
                    find.add_clause([-aux]+[X(u,c) for c in outside])
                    clause.append(aux)
                find.add_clause(clause)

        fresh = 7*m
        @lru_cache(None)
        def conjunction(xs):
            nonlocal fresh
            if len(xs)==1: return xs[0]
            fresh += 1
            z = fresh
            for x in xs: adversary.add_clause([-z,x])
            return z

        def exclude_covered(c):
            # A word fails this fixed coloring exactly if some cell
            # rejects it or some ordinary vertex sees only a color pair.
            violations = set()
            for t,vs in enumerate(cells):
                cs = tuple(c[v] for v in vs)
                for k in range(4):
                    if not legal(k,*cs): violations.add(T(t,k))
            for v in range(H):
                base = {c[u] for u in fixed[v]}
                for P in pairs:
                    if not base.issubset(P): continue
                    term = []
                    for t,k,u in inc[v]:
                        # Must be plain, and must not contribute an
                        # outside color via its diagonal.
                        term.append(T(t,6 if c[u] in P else 9-k))
                    violations.add(conjunction(tuple(sorted(term))))
            adversary.add_clause(sorted(violations))

        found = 0
        while monotonic()-start < budget:
            if not adversary.solve():
                print("ALL COVERED", "layers",d,"sectors",n,"words",6**m,
                      "joint witness orbits used",found,
                      "seconds",round(monotonic()-start,2),flush=True)
                return
            model = set(adversary.get_model())
            word = [next(k for k in range(6) if T(t,k) in model) for t in range(m)]
            assumptions = [T(t,k) for t,k in enumerate(word)]
            if not find.solve(assumptions=assumptions):
                print("NO JOINT WITNESS; individual caps not decided",d,n,
                      "word by layers", [word[r*n:(r+1)*n] for r in range(d)],
                      "previous orbits",found,flush=True)
                return
            model = set(find.get_model())
            c = [next(k for k in range(4) if X(v,k) in model) for v in range(H+1)]
            assert set(c[:n]) == {0,1,2} and all(c[i]!=c[(i+1)%n] for i in range(n))
            assert all(legal(k,*(c[v] for v in vs)) for k,vs in zip(word,cells))
            for v in range(H):
                if not any(word[t]<4 for t,_,_ in inc[v]):
                    N = fixed[v] | {u for t,k,u in inc[v] if word[t]==k}
                    assert len({c[u] for u in N}) >= min(3,len(N))
            for sign in (-1,1):
                for shift in range(n):
                    cc = [c[r*n+(shift+sign*i)%n] for r in range(d+1)
                          for i in range(n)] + [3]
                    exclude_covered(cc)
            found += 1
        print("TIME BUDGET, incomplete",d,n,"joint witness orbits",found,flush=True)

for d,n,budget in [(1,3,7),(1,4,8),(1,5,12),(2,5,100),
                   (2,3,15),(2,4,35),(1,6,12),(2,6,65)]:
    experiment(d,n,budget)
```
