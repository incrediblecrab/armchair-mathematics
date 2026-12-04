```python
from itertools import combinations, islice
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4

start = monotonic()
V = range(28)
edges = list(combinations(V, 2))
B = {e: i for i, e in enumerate(edges, 1)}  # positive = blue
def edge(u, v):
    return (u, v) if u < v else (v, u)

outer = [range(7), range(16, 21), range(21, 28)]
fixed = {e for block in outer for e in combinations(block, 2)}
cnf = [[-B[e]] for e in sorted(fixed)]
for a, b, c, d in combinations(V, 4):
    cnf.append([-B[a,b], -B[b,c], -B[c,d], -B[a,d]])

# L[u,v][k-1] means directed red rank >= k. A nested path
# starting u,v has at most |u-v| edges, so larger levels are unnecessary.
L = {}
top = len(B)
for u in V:
    for v in V:
        if u == v:
            continue
        levels = [-B[edge(u, v)]]
        for k in range(2, min(7, abs(u-v)) + 1):
            top += 1
            cnf.append([-top, levels[-1]])
            levels.append(top)
        L[u,v] = levels

for (u, v), parent in L.items():
    for w in range(min(u,v)+1, max(u,v)):
        for k, child in enumerate(L[v,w], 1):
            clause = [-parent[0], -child]
            if k < len(parent):
                clause.append(parent[k])
            cnf.append(clause)

def zig(z):
    return tuple(z[i//2] if i % 2 == 0 else z[-1-i//2] for i in range(len(z)))

# Redundant short clauses: a red prefix can be finished for free if
# sufficiently many strictly interior vertices belong to its last vertex's red clique.
short = set()
owner = {v: block for block in outer for v in block}
for k in (2, 3, 4):
    for sub in combinations(V, k+1):
        for p in (zig(sub), zig(sub[::-1])):
            u, v = p[-2:]
            if v not in owner:
                continue
            block = owner[v]
            ninside = min(max(u,v), block.stop) - max(min(u,v)+1, block.start)
            if ninside < 8-k:
                continue
            ep = [edge(x,y) for x,y in zip(p,p[1:])]
            if not any(e in fixed for e in ep):
                short.add(tuple(sorted(B[e] for e in ep)))
cnf.extend(sorted(short))

local = list(combinations(range(9), 2))
p = zig(tuple(range(9)))
F = {edge(x,y) for x,y in zip(p,p[1:])}
R = {edge(8-x,8-y) for x,y in F}
pairs = [(e,f) for e,f in combinations(local, 2)
         if e[1] <= f[0] and {e,f} & F and {e,f} & R]
excluded = {((0,2),(2,6)), ((0,2),(3,5))}
assert len(pairs) == 21 and excluded <= set(pairs)
todo = [ef for ef in pairs if ef not in excluded]
S = {e: B[e[0]+7,e[1]+7] for e in local}
print("variables, clauses, redundant short clauses, remaining pairs:",
      top, len(cnf), len(short), len(todo), flush=True)

def certify(model, pair):
    positive = {x for x in model if x > 0}
    blue = np.zeros((28,28), dtype=bool)
    for (u,v), var in B.items():
        blue[u,v] = blue[v,u] = var in positive
    assert not any(blue[e] for e in fixed)
    if pair is not None:
        assert {e for e in local if blue[e[0]+7,e[1]+7]} == set(pair)
    print("Blue larger neighbors, in vertex order:",
          [np.flatnonzero(blue[u] & (np.arange(28)>u)).tolist() for u in V], flush=True)
    f = r = c = n9 = n4 = 0
    forward = (0,8,1,7,2,6,3,5,4)
    backward = (8,0,7,1,6,2,5,3,4)
    it = combinations(V,9)
    while batch := list(islice(it,32768)):
        z = np.asarray(batch, dtype=np.intp)
        n9 += len(z)
        for orient in (forward, backward):
            hit = np.ones(len(z), dtype=bool)
            for i,j in zip(orient, orient[1:]):
                hit &= ~blue[z[:,i],z[:,j]]
            if orient == forward:
                f += int(hit.sum())
            else:
                r += int(hit.sum())
    for i,j,k,l in combinations(V,4):
        n4 += 1
        c += int(blue[i,j] and blue[j,k] and blue[k,l] and blue[i,l])
    print("checked nine-subsets, four-subsets, (F,R,C):", n9,n4,(f,r,c), flush=True)
    assert (n9,n4,f,r,c) == (6906900,20475,0,0,0)

with Glucose4(bootstrap_with=cnf) as solver:
    def attempt(pair, seconds):
        assumptions = [] if pair is None else [
            var if e in pair else -var for e,var in S.items()]
        timer = Timer(seconds, solver.interrupt)
        timer.daemon = True
        timer.start()
        try:
            result = solver.solve_limited(assumptions=assumptions, expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            solver.clear_interrupt()
        label = "S unrestricted" if pair is None else pair
        print(label, {True:"SAT", False:"UNSAT", None:"UNKNOWN"}[result],
              "elapsed", round(monotonic()-start,2), flush=True)
        if result is True:
            certify(solver.get_model(), pair)
        elif result is False and assumptions:
            core = solver.get_core() or []
            assert set(core) <= set(assumptions)
            solver.add_clause([-lit for lit in core])
        return result

    unresolved = []
    found = False
    for pair in todo:
        result = attempt(pair, 6)
        if result is True:
            found = True
            break
        if result is None:
            unresolved.append(pair)
    while not found and unresolved and monotonic()-start < 250:
        pair = unresolved.pop(0)
        result = attempt(pair, min(20, 255-(monotonic()-start)))
        if result is True:
            found = True
        elif result is None:
            unresolved.append(pair)
    if not found and not unresolved:
        print("All 19 UNSAT; removing all 36 S-edge assumptions.", flush=True)
        attempt(None, max(1, 268-(monotonic()-start)))
    elif unresolved and not found:
        print("Unresolved pairs:", unresolved, flush=True)
```
