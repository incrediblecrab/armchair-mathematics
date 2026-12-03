```python
from itertools import combinations
from pysat.solvers import Solver

# Restrict to a subset of the five pinned blocks by fixing the rest to zero.
# Find small UNSAT restrictions that together cover the three requested cubes.
targets = [(2, 3), (1, 4), (0, 5)]
obstructions = []

def instance(a, b):
    n = a + 2*b
    cs = [[-1]]
    for i in range(a):
        cs.append([1 + (1 << i)])
    for i in range(a, n, 2):
        cs += [[1 + (3 << i)], [-(1 + (1 << i))], [-(1 + (2 << i))]]
    for x in range(1 << n):
        for tri in combinations((1 + (x ^ (1 << j)) for j in range(n)), 3):
            cs.append([x+1, *(-y for y in tri)])
            cs.append([-(x+1), *tri])
    return n, cs

for a, b in sorted({(a, b) for A, B in targets for a in range(A+1)
                     for b in range(B+1)}, key=lambda t: (t[0]+2*t[1],t)):
    if any(c <= a and d <= b for c, d in obstructions):
        continue
    n, cs = instance(a, b)
    with Solver(name='g4', bootstrap_with=cs) as s:
        if s.solve():
            print("SAT", (a,b), flush=True)
            continue
    obstructions.append((a,b))
    # Extract an independently replayable small core, using selector assumptions.
    vtop = 1 << n
    with Solver(name='g4', bootstrap_with=[
        c + [-(vtop+j+1)] for j,c in enumerate(cs)]) as s:
        assert not s.solve(assumptions=list(range(vtop+1, vtop+1+len(cs))))
        inds = {u-vtop-1 for u in s.get_core()}
    pool = sorted(inds)
    with Solver(name='g4', bootstrap_with=[
        cs[j] + [-(vtop+i+1)] for i,j in enumerate(pool)]) as s:
        keep = set(range(len(pool)))
        for i in range(len(pool)):
            if i in keep and not s.solve(assumptions=[vtop+k+1 for k in sorted(keep-{i})]):
                keep = {u-vtop-1 for u in s.get_core()}
    core = [cs[pool[i]] for i in sorted(keep)]
    with Solver(name='g4', bootstrap_with=core) as s:
        assert not s.solve()
    print("UNSAT", (a,b), "dimension", n, "core clauses", len(core),
          "vertices used", len({abs(u) for c in core for u in c}), flush=True)
    print("core clause indices (0-based):", [pool[i] for i in sorted(keep)], flush=True)
print("coverage:", {t:[p for p in obstructions if all(i<=j for i,j in zip(p,t))]
                    for t in targets})
```
