```python
from itertools import combinations
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
n = 28
vertices = range(n)
edges = list(combinations(vertices, 2))
E = {p: i for i, p in enumerate(edges, 1)}
left = list(combinations(range(7), 2))
right = [(27-b, 27-a) for a, b in left]
cnf = []
nv = len(E)

def fresh():
    global nv
    nv += 1
    return nv

# A diagonal cannot have a common blue neighbor on each of its two open arcs.
arc = {p: fresh() for p in edges if 1 < p[1]-p[0] < n-1}
for a, b, c in combinations(vertices, 3):
    ab, ac, bc = E[a,b], E[a,c], E[b,c]
    if (a,c) in arc:
        cnf.append([-ab, -bc, arc[a,c]])
    if (a,b) in arc:
        cnf.append([-ac, -bc, -arc[a,b]])
    if (b,c) in arc:
        cnf.append([-ab, -ac, -arc[b,c]])
ncycle = len(cnf)

# p(k,l,r,d) is forced if a red k-vertex alternating path in [l,r]
# starts at l (d=0) or r (d=1). Exact existence satisfies every clause.
@cache
def p(k,l,r,d):
    assert r-l+1 >= k >= 2
    z = fresh()
    if r-l+1 > k:
        inner = p(k,l+1,r,d) if d else p(k,l,r-1,d)
        cnf.append([-inner, z])
    clause = [E[l,r], z]
    if k > 2:
        tail = p(k-1,l,r-1,0) if d else p(k-1,l+1,r,1)
        clause.append(-tail)
    cnf.append(clause)
    return z

for l,r in edges:
    if r-l >= 8:
        cnf.extend([[E[l,r], -p(8,l+1,r,1)],
                    [E[l,r], -p(8,l,r-1,0)]])
npath = len(cnf)-ncycle

# Redundant direct clauses shorten propagation on nearly red ends.
order = (0,8,1,7,2,6,3,5,4)
direct_sets = set()
for x,y in combinations(range(7,28),2):
    s = (*range(7),x,y)
    direct_sets.update((s, tuple(27-j for j in reversed(s))))
for a in range(20):
    for rest in combinations(range(a+1,min(n,a+11)),8):
        direct_sets.add((a,*rest))
for s in sorted(direct_sets):
    for t in (s,s[::-1]):
        path = [t[j] for j in order]
        cnf.append([E[min(u,v),max(u,v)] for u,v in zip(path,path[1:])])

def check_model(model, units):
    pos = set(x for x in model if x > 0)
    assert all((abs(x) in pos) == (x > 0) for x in units)
    blue = [[False]*n for _ in vertices]
    for (a,b), x in E.items():
        blue[a][b] = blue[b][a] = x in pos
    rows = [[b for b in range(a+1,n) if blue[a][b]] for a in vertices]
    print("SAT coloring: larger blue neighbors by row", rows, flush=True)
    F = R = C = s9 = s4 = 0
    for a,b,c,d,e,f,g,h,i in combinations(vertices,9):
        s9 += 1
        if not blue[a][i]:
            F += not (blue[i][b] or blue[b][h] or blue[h][c] or blue[c][g]
                      or blue[g][d] or blue[d][f] or blue[f][e])
            R += not (blue[a][h] or blue[h][b] or blue[b][g] or blue[g][c]
                      or blue[c][f] or blue[f][d] or blue[d][e])
    for a,b,c,d in combinations(vertices,4):
        s4 += 1
        C += blue[a][b] and blue[b][c] and blue[c][d] and blue[a][d]
    print("independent census", s9, s4, (F,R,C), flush=True)
    assert (s9,s4,F,R,C) == (6906900,20475,0,0,0)

def check_rup(units, proof):
    digest = sha256()
    additions = 0
    with Minisat22() as v:
        root_ok = True
        for clause in (*cnf, *([x] for x in units)):
            if root_ok:
                root_ok = v.add_clause(clause,no_return=False)
        # Ignoring deletions is sound for RUP. Explicitly test the empty
        # clause even if the logger omitted a final root-level conflict.
        for line in [*proof, "0"]:
            w = line.split()
            if not w or w[0] == "d":
                continue
            assert w[-1] == "0"
            clause = list(map(int,w[:-1]))
            if root_ok and v.propagate(assumptions=[-x for x in clause])[0]:
                return False, additions, "non-RUP addition"
            additions += 1
            digest.update((" ".join(w)+"\n").encode())
            if not clause:
                return True, additions, digest.hexdigest()
            if root_ok:
                root_ok = v.add_clause(clause,no_return=False)

print("variables, arc clauses, interval-path clauses, direct-path clauses:",
      nv,ncycle,npath,2*len(direct_sets),flush=True)
results = {}
for i in reversed(range(21)):
    units = [E[left[i]]] + [-E[pair] for j in range(i)
                             for pair in (left[j],right[j])]
    seconds = min(12.0, max(0.25, (start+250-monotonic())/(i+1)))
    with Glucose4(bootstrap_with=cnf,with_proof=True) as solver:
        for x in units:
            solver.add_clause([x])
        solver.conf_budget(180000)
        timer = Timer(seconds,solver.interrupt)
        timer.start()
        t = monotonic()
        try:
            answer = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            solver.clear_interrupt()
        info = (solver.accum_stats()["conflicts"],round(monotonic()-t,2))
        if answer is True:
            print("branch",i,left[i],"SAT",info,flush=True)
            check_model(solver.get_model(),units)
            results[i] = "verified SAT"
            break
        if answer is False:
            ok, steps, detail = check_rup(units,solver.get_proof() or [])
            results[i] = "checked UNSAT" if ok else "unresolved proof"
            print("branch",i,left[i],results[i],info,steps,detail,flush=True)
        else:
            results[i] = "unresolved"
            print("branch",i,left[i],"unresolved",info,flush=True)
print("branch summary (zero-based)",sorted(results.items()),flush=True)
```
