```python
from itertools import combinations, pairwise
from math import comb
from pysat.solvers import Glucose4

V = range(1, 23)
edges = list(combinations(V, 2))
X = {e: i for i, e in enumerate(edges, 1)}
m = len(edges)

# The supplied colouring is a phase hint, not a clause or assumption.
blocks = [(1, 2), *(tuple(range(s, s + 3)) for s in range(3, 21, 3)), (21, 22)]
seed = {e for block in blocks for e in combinations(block, 2)}
seed.update([(1, 3), (1, 4), (1, 21), (2, 21), (2, 22), (20, 22)])
seed.update((b, b + j) for b in (5, 8, 11, 14, 17) for j in (1, 2))

def target_counts(blue):
    red8 = sum(
        (t[0], t[-1]) not in blue and all(e not in blue for e in pairwise(t))
        for t in combinations(V, 8)
    )
    blue4 = sum(
        (a, d) in blue and (b, d) in blue and (b, c) in blue
        for a, b, c, d in combinations(V, 4)
    )
    return red8, blue4

print("Supplied colouring:", len(seed), "blue edges; target counts:", target_counts(seed),
      flush=True)

with Glucose4(with_proof=True) as solver:
    hints = []
    for (b, d), x in X.items():
        first, leftmost = m + x, 2*m + x
        solver.add_clause([-x, first, leftmost])
        solver.add_clause([-first, x])
        solver.add_clause([-leftmost, x])
        for c in range(b + 1, d):
            solver.add_clause([-first, -X[b, c]])
        for a in range(1, b):
            solver.add_clause([-leftmost, -X[a, d]])

        blue = (b, d) in seed
        first_ok = blue and not any((b, c) in seed for c in range(b + 1, d))
        leftmost_ok = blue and not any((a, d) in seed for a in range(1, b))
        hints.extend([x if blue else -x, first if first_ok else -first,
                      leftmost if leftmost_ok else -leftmost])

    for t in combinations(V, 8):
        solver.add_clause([X[e] for e in pairwise(t)] + [X[t[0], t[-1]]])

    solver.set_phases(hints)
    assert solver.solve(), "Unexpected UNSAT despite the explicit colouring"
    positive = {v for v in solver.get_model() if v > 0}

blue = {e for e, x in X.items() if x in positive}
first = {e for e, x in X.items() if m + x in positive}
leftmost = {e for e, x in X.items() if 2*m + x in positive}

# Regenerate the role constraints by triples; check cycle clauses and AP4
# independently of the role variables, directly on ordered vertex subsets.
assert blue == first | leftmost
for a, b, c in combinations(V, 3):
    assert not ((a, c) in first and (a, b) in blue)
    assert not ((b, c) in leftmost and (a, c) in blue)
red8, blue4 = target_counts(blue)
assert (red8, blue4) == (0, 0)
print("Unrestricted SAT; same colouring as supplied:", blue == seed)
print("Red MC8:", red8, "of", comb(22, 8), "| Blue AP4:", blue4, "of", comb(22, 4))
print("Blue edges (all others red):", sorted(blue))
```
