```python
from itertools import combinations, permutations, product
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
V = tuple(range(8))
I, O = {0, 1, 2}, {3, 4, 5}
E = [(u, v) for u in V for v in V if u != v]
idx = {e:i for i,e in enumerate(E)}
allbits = (1 << 56) - 1
rows = [sum(1 << i for i,(u,v) in enumerate(E) if u == x) for x in V]
cols = [sum(1 << i for i,(u,v) in enumerate(E) if v == x) for x in V]

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def degrees(g):
    return [((g & cols[x]).bit_count() + (x in I),
             (g & rows[x]).bit_count() + (x in O)) for x in V]

C = set()
for b in range(1, 256):
    U = set(indices(b))
    outside = set(V) - U
    for ports, rev in ((O, False), (I, True)):
        t = len(U & ports)
        if t < 3:
            for S in combinations(sorted(outside), 2-t):
                C.add(sum(1 << idx[(v,u) if rev else (u,v)]
                          for u in U for v in outside.difference(S)))
cuts = []
for m in sorted(C, key=lambda a:(a.bit_count(), a)):
    if not any(d & m == d for d in cuts):
        cuts.append(m)
assert len(cuts) == 733

# A minimal feasible set is a minimal hitting set. Each selected arc must
# be the unique hit of a cut. A tail of outdegree 3 or head of indegree 3
# already guarantees this, so only heavy arcs need explicit witnesses.
F = [[i+1 for i in indices(c)] for c in cuts]
nextvar = 56
def fresh():
    global nextvar
    nextvar += 1
    return nextvar

def high(mask, seam):
    h = fresh()
    xs = [i+1 for i in indices(mask)]
    t = 4 - seam
    for A in combinations(xs, len(xs)-t+1):
        F.append([-h, *A])
    for A in combinations(xs, t):
        F.append([h, *(-a for a in A)])
    return h

ho = [high(rows[x], int(x in O)) for x in V]
hi = [high(cols[x], int(x in I)) for x in V]
joint = [fresh() for x in V]
for x in V:
    F.append([ho[x], hi[x], joint[x]])
    F.append([-joint[x], -ho[x]])
    F.append([-joint[x], -hi[x]])

witness = [[] for _ in E]
nwc = 0
for c in cuts:
    ix = list(indices(c))
    poss = []
    for i in ix:
        u,v = E[i]
        g = (allbits ^ c) | (1 << i)
        if ((g & rows[u]).bit_count() + (u in O) >= 4
                and (g & cols[v]).bit_count() + (v in I) >= 4):
            poss.append(i)
    if not poss:
        continue
    nwc += 1
    w = fresh()
    for i in poss:
        witness[i].append(w)
    for i,j in combinations(ix, 2):
        F.append([-w, -i-1, -j-1])
for i,(u,v) in enumerate(E):
    F.append([-i-1, -ho[u], -hi[v], *witness[i]])

# Choose a lexicographic representative under port relabeling and reversal.
# Ordering the degree flags first makes the high-out vertices a suffix of
# each port class. Truncating a lex-leader only weakens symmetry breaking.
def lex_leader(a, b):
    p = None
    for x,y in zip(a,b):
        if x == y:
            continue
        guard = [] if p is None else [-p]
        F.append(guard + [-x, y])
        q = fresh()
        F.append(guard + [-x, q])
        F.append(guard + [y, q])
        p = q

flags = [v for x in V for v in (ho[x], hi[x])]
for ip,op,np in product(permutations(sorted(I)), permutations(sorted(O)),
                        permutations((6,7))):
    for trans in (False, True):
        m = (op+ip+np) if trans else (ip+op+np)
        other = [v for x in V for v in
                 ((hi[m[x]], ho[m[x]]) if trans else (ho[m[x]], hi[m[x]]))]
        a = flags + list(range(1, 25))
        b = other + [1+idx[(m[v],m[u]) if trans else (m[u],m[v])]
                     for u,v in E[:24]]
        lex_leader(a,b)

goal = [fresh(), fresh()]
for x in V:
    F.append([-goal[0], -joint[x]])
for x,y in combinations(V, 2):
    F.append([-goal[1], -joint[x], -joint[y]])

profiles = list(product(range(4),range(4),range(3)))
profiles.sort(key=lambda t:(abs(sum(t)-4),t))
def assumptions(t):
    return [ho[x] if j >= len(group)-h else -ho[x]
            for group,h in zip(((0,1,2),(3,4,5),(6,7)),t)
            for j,x in enumerate(group)]

print("cuts, possible heavy-witness cuts, variables, clauses:",
      len(cuts), nwc, nextvar, len(F), flush=True)
with Solver(name="m22", bootstrap_with=F) as solver:
    found = False
    for target in (0,1):
        pending = list(profiles)
        done = []
        for budget in (300, 1800, 8000, 20000, 20000, 20000):
            deferred = []
            for j,t in enumerate(pending):
                if monotonic()-start > 248:
                    deferred.extend(pending[j:])
                    break
                solver.conf_budget(budget)
                res = solver.solve_limited(assumptions=[goal[target], *assumptions(t)])
                if res is None:
                    deferred.append(t)
                elif res is False:
                    done.append(t)
                else:
                    model = set(solver.get_model())
                    g = sum(1 << i for i in range(56) if i+1 in model)
                    assert all(c & g for c in cuts)
                    assert all(any(c & g == 1 << i for c in cuts)
                               for i in indices(g))
                    assert degrees(g).count((3,3)) <= target
                    print("SAT target, profile, degrees:", target,t,degrees(g))
                    print("internal row masks:",
                          [sum(1<<v for v in V if v!=u and g>>idx[u,v]&1)
                           for u in V], flush=True)
                    found = True
                    break
            pending = deferred
            print("target, conflict budget, UNSAT profiles, unresolved:",
                  target,budget,len(done),len(pending), flush=True)
            if found or not pending or monotonic()-start > 248:
                break
        if not found:
            print("target",target,"unresolved profiles:", sorted(pending),
                  flush=True)
        if found or pending:
            break
```
