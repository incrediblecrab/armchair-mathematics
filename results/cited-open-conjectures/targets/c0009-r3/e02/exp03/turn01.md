```python
from itertools import combinations, pairwise
from math import comb
from functools import reduce
from operator import or_
from pysat.solvers import Solver
import numpy as np

n = 25
V = range(n)
# Positive variable means red. Gap 24 occurs only at start parity 0.
def var(i, j):
    return 1 + 2 * (j - i - 1) + (i % 2)

bit = [[0] * n for _ in V]
for i, j in combinations(V, 2):
    bit[i][j] = 1 << (var(i, j) - 1)
assert {var(i, j) for i, j in combinations(V, 2)} == set(range(1, 48))

def literals(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()
        mask ^= b

red = set()
for i, j, k, l in combinations(V, 4):
    common = bit[i][l] | bit[j][k]
    red.add(common | bit[j][l])  # i,l,j,k
    red.add(common | bit[i][k])  # l,i,k,j

# Check that the proposed parity restriction discards no additional palettes.
parity_triples = 0
for p in range(2):
    for q in range(2):
        group = {bit[i][j] for i, j in combinations(V, 2)
                 if i % 2 == p and j % 2 == q}
        for x, y, z in combinations(group, 3):
            assert (x | y | z) in red
            parity_triples += 1

# Every increasing nine-tuple translates left by an even amount to start at 0 or 1.
blue = {}
normalized = expanded = 0
for s in (0, 1):
    for tail in combinations(range(s + 1, n), 8):
        t = (s,) + tail
        m = bit[s][t[-1]]
        for i, j in pairwise(t):
            m |= bit[i][j]
        blue.setdefault(m, t)
        normalized += 1
        expanded += 1 + (n - 1 - t[-1]) // 2
assert expanded == comb(n, 9)
print("variables, raw red paths, distinct red clauses, implied parity triples:",
      47, 2 * comb(n, 4), len(red), parity_triples)
print("raw nine-tuples, translation representatives, distinct blue clauses:",
      expanded, normalized, len(blue))

ordered = sorted(blue, key=lambda m: (m.bit_count(), m))
negative = [[-x for x in literals(m)] for m in sorted(red)]
core_masks = None
with Solver(name="g4", bootstrap_with=negative) as solver:
    selectors = []
    end = 8
    while True:
        for idx in range(len(selectors), min(end, len(ordered))):
            sel = 48 + idx
            solver.add_clause([-sel, *literals(ordered[idx])])
            selectors.append(sel)
        if not solver.solve(assumptions=selectors):
            core = sorted(solver.get_core())
            for sel in core.copy():
                if sel not in core:
                    continue
                trial = [x for x in core if x != sel]
                if not solver.solve(assumptions=trial):
                    core = sorted(solver.get_core())
            core_masks = [ordered[x - 48] for x in core]
            print("UNSAT; blue clauses added, blue clauses in reduced core:",
                  len(selectors), len(core))
            break
        if len(selectors) == len(ordered):
            model = set(solver.get_model())
            U = np.zeros((n, n), dtype=np.int64)
            for i, j in combinations(V, 2):
                U[i, j] = int(var(i, j) not in model)
            fwd = rev = 0
            for i, j, k, l in combinations(V, 4):
                if not U[i, l] and not U[j, k]:
                    fwd += int(not U[j, l])
                    rev += int(not U[i, k])
            cycles = int((U * np.linalg.matrix_power(U, 8)).sum())
            print("SAT; red gaps by starting parity:",
                  [[d for d in range(1, n-p) if var(p, p+d) in model] for p in (0, 1)])
            print("direct counts (forward red, reflected red, blue C9):", fwd, rev, cycles)
            assert (fwd, rev, cycles) == (0, 0, 0)
            break
        end *= 2

if core_masks is not None:
    # Solver-independent exhaustive check on the actual nine-tuples in the core.
    # An unhit perimeter forces at least one of its types red; branch on every choice.
    tuples = [blue[m] for m in core_masks]
    def edge_type(i, j):
        a, b = sorted((i, j))
        return (a % 2, b - a)
    perimeters = sorted(
        [frozenset(edge_type(t[i], t[(i+1) % 9]) for i in range(9)) for t in tuples],
        key=lambda c: (len(c), sorted(c)))
    active_types = frozenset().union(*perimeters)
    paths = set()
    for t in combinations(V, 4):
        for order in ((0, 3, 1, 2), (3, 0, 2, 1)):
            path = frozenset(edge_type(t[a], t[b]) for a, b in pairwise(order))
            if path <= active_types:
                paths.add(path)
    nodes = leaves = max_depth = 0
    def check(chosen):
        global nodes, leaves, max_depth
        nodes += 1
        max_depth = max(max_depth, len(chosen))
        if any(path <= chosen for path in paths):
            leaves += 1
            return
        c = next((c for c in perimeters if chosen.isdisjoint(c)), None)
        assert c is not None, ("core has an avoiding palette", chosen)
        for x in sorted(c):
            check(chosen | {x})
    check(frozenset())
    print("independent exhaustive check passed; active types, nodes, red leaves, depth:",
          len(active_types), nodes, leaves, max_depth)
    print("core perimeters as (start, eight successive gaps):")
    for t in tuples:
        print((t[0], *(b-a for a, b in pairwise(t))))
```
