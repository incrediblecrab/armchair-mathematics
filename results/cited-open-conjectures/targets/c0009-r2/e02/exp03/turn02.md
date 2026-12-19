```python
from itertools import combinations, pairwise
from time import monotonic
from pysat.solvers import Solver, NoSuchSolverError

# Every repair of the published seed, at every budget, must satisfy this
# seed-independent necessary condition. UNSAT therefore tests all three
# budgets without substituting a different clique witness for the missing one.
n = 21
V = range(n)
edges = list(combinations(V, 2))
R = {e: k for k, e in enumerate(edges, 1)}  # positive = red
T = 211
nv = T
cnf = [[T]]

def fresh():
    global nv
    nv += 1
    return nv

def clause(*ls):
    s = set(ls)
    if T not in s and not any(-x in s for x in s):
        cnf.append(sorted(s - {-T}))

def step(old, edge, pred):
    # z iff old OR (edge AND pred)
    z = fresh()
    clause(-old, z)
    clause(-edge, -pred, z)
    clause(-z, old, edge)
    clause(-z, old, pred)
    return z

# F[k,i,j]: a red k-edge alternating path starts at i and stays in [i,j].
# H is the reflection, starting at j. Removing the first edge switches sides.
F, H = {}, {}
for gap in range(1, n):
    for i in range(n-gap):
        j = i + gap
        e = R[i,j]
        for k in range(1, min(5, gap)+1):
            p = T if k == 1 else H.get((k-1,i+1,j), -T)
            q = T if k == 1 else F.get((k-1,i,j-1), -T)
            F[k,i,j] = step(F.get((k,i,j-1), -T), e, p)
            H[k,i,j] = step(H.get((k,i+1,j), -T), e, q)
            if k > 1:
                clause(-F[k,i,j], F[k-1,i,j])
                clause(-H[k,i,j], H[k-1,i,j])
        if gap >= 6:
            clause(-e, -H[5,i+1,j])
            clause(-e, -F[5,i,j-1])

# A blue two-edge increasing path from i to k cannot have a common blue
# neighbor outside [i,k]. Include the direct perimeter clauses as well.
P = {(i,j): fresh() for i,j in edges}
for i,j,k in combinations(V, 3):
    clause(R[i,j], R[j,k], P[i,k])
    clause(R[i,k], R[j,k], -P[i,j])
    clause(R[i,j], R[i,k], -P[j,k])
for i,j,k,l in combinations(V, 4):
    clause(R[i,j], R[j,k], R[k,l], R[i,l])

# Extra propagation: if il is blue, the blue neighbors of i on the left
# of a cut and of l on its right span a RED biclique (else a blue perimeter).
# Side sizes 3 and 4, in either order, already give a red alternating P7.
A, B = {}, {}
for gap in range(1, n):
    for i in range(n-gap):
        j = i+gap
        for k in range(1, min(4,gap)+1):
            a = T if k == 1 else A.get((k-1,i,j-1), -T)
            b = T if k == 1 else B.get((k-1,i+1,j), -T)
            A[k,i,j] = step(A.get((k,i,j-1), -T), -R[i,j], a)
            B[k,i,j] = step(B.get((k,i+1,j), -T), -R[i,j], b)
for i,l in edges:
    for t in range(i+1,l-1):
        for a,b in ((3,4),(4,3)):
            if (a,i,t) in A and (b,t+1,l) in B:
                clause(R[i,l], -A[a,i,t], -B[b,t+1,l])

s = None
for name in ("cadical195", "cadical153", "g4"):
    try:
        s = Solver(name=name, bootstrap_with=cnf)
        break
    except NoSuchSolverError:
        pass
assert s is not None
print("solver", name, "variables", nv, "clauses", len(cnf), flush=True)

# Exhaustive partition by the first blue edge along one actual alternating P7.
path = [0,20,1,19,2,18,3]
es = [R[tuple(sorted(e))] for e in pairwise(path)]
cases = {k: es[:k] + [-es[k]] for k in reversed(range(6))}
start = monotonic()
found = False
while cases and not found and monotonic()-start < 265:
    for k in list(cases):
        s.conf_budget(3500)
        res = s.solve_limited(assumptions=cases[k])
        if res is False:
            print("UNSAT first blue at edge", k+1, "of", path,
                  "elapsed", round(monotonic()-start,1), flush=True)
            s.add_clause([-x for x in cases.pop(k)])
        elif res is True:
            model = set(s.get_model())
            blue = {e for e in edges if -R[e] in model}
            def red(x,y):
                return (min(x,y), max(x,y)) not in blue
            counts = [0,0,0]
            for xs in combinations(V,7):
                for h, order in enumerate(((0,6,1,5,2,4,3),(6,0,5,1,4,2,3))):
                    counts[h] += all(red(xs[u],xs[v]) for u,v in pairwise(order))
            for i,j,m,l in combinations(V,4):
                counts[2] += {(i,j),(j,m),(m,l),(i,l)} <= blue
            assert counts == [0,0,0]
            print("SAT; independent (forward,reflected,cycle)", counts,
                  "blue edges", len(blue), "blue mask lex pairs LSB first",
                  hex(sum(1 << (R[e]-1) for e in blue)), flush=True)
            found = True
            break
        if monotonic()-start >= 265:
            break
print("unresolved first-blue indices (1-based)", [k+1 for k in cases] if not found else None,
      "conflicts", s.accum_stats().get("conflicts"), flush=True)
if not cases and not found:
    print("Every repaired coloring excluded: red-to-blue budgets 0, 1, 2 all UNSAT.")
s.delete()
```
