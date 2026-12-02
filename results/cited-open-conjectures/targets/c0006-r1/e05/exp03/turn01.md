```python
from itertools import combinations
from math import comb
from pysat.solvers import Minisat22

V = tuple(range(1, 25))
pairs = list(combinations(V, 2))
fullpairs = list(combinations(range(1, 26), 2))
F = []
nv = 0

def fresh():
    global nv
    nv += 1
    return nv

E = {ij: fresh() for ij in pairs}  # All 276 prefix edge colours are free.
P = {2: E}
for t in range(3, 7):
    P[t] = {}
    for i, j in pairs:
        if j - i >= t - 1:
            q = P[t][i, j] = fresh()
            for h in range(i + t - 2, j):
                F.append([-P[t-1][i, h], -E[h, j], q])

for (i, h), q in P[6].items():
    for j in range(h + 1, 25):
        F.append([-q, -E[h, j], -E[i, j]])

for a, b, c, d, z in combinations(V, 5):
    F.append([E[a, z], E[b, z], E[b, d], E[c, d]])

D = {b: fresh() for b in V}
for b, c, d in combinations(V, 3):
    F.append([E[b, d], E[c, d], D[b]])

# Selector 25 means no blue neighbour. Multiple true selectors are harmless:
# each true selector must independently pass its entire extension test.
S = {a: fresh() for a in range(1, 26)}
F.append(list(S.values()))
for a, s in S.items():
    for (x, y), q in P[6].items():
        if a != x and a != y:
            F.append([-s, -q] + [-D[v] for v in (x, y) if v > a])

def exact_prefix(red):
    danger = {b for b, c, d in combinations(V, 3)
              if (b, d) not in red and (c, d) not in red}
    paths = {2: set(red)}
    for t in range(3, 7):
        paths[t] = {(i, j) for i, j in P[t]
                    if any((i, h) in paths[t-1] and (h, j) in red
                           for h in range(i + t - 2, j))}
    return danger, paths

def extensions(red):
    danger, paths = exact_prefix(red)
    threats = paths[6]
    print("dangerous:", sorted(danger), "threat pairs:", len(threats))
    out = {}
    for a in S:
        forced = {v for v in V if v < a or (v > a and v in danger)}
        if not any(x in forced and y in forced for x, y in threats):
            out[a] = red | {(v, 25) for v in forced}
    print("exactly feasible branches (25=none):", list(out))
    return out

def certify(red, label):
    vertices = range(1, 26)
    mc = sum((a, b) in red and (b, c) in red and (c, d) in red
             and (d, e) in red and (e, f) in red and (f, g) in red
             and (a, g) in red
             for a, b, c, d, e, f, g in combinations(vertices, 7))
    ap = sum((a, z) not in red and (b, z) not in red and
             (b, d) not in red and (c, d) not in red
             for a, b, c, d, z in combinations(vertices, 5))
    print(label, "red MC7:", mc, "/", comb(25, 7),
          "blue AP5:", ap, "/", comb(25, 5), "red edges:", len(red))
    if (mc, ap) == (0, 0):
        print("lexicographic bits (1=red):",
              ''.join('1' if ij in red else '0' for ij in fullpairs))
    return mc, ap

# A phase suggestion, not clauses or assumptions: route red paths starting
# at 1 through the last vertex of each consecutive four-vertex block.
fours = [tuple(range(i, i + 4)) for i in range(3, 23, 4)]
blocks = [(1, 2), *fours, (23, 24, 25)]
blue = {ij for block in blocks for ij in combinations(block, 2)}
for src, block in zip([1] + [b[-1] for b in fours[:-1]], fours):
    blue.update((src, j) for j in block[:3])
blue.update([(1, 23), (1, 24), (2, 23), (2, 24), (2, 25), (22, 25)])
hint = set(fullpairs) - blue
certify(hint, "phase suggestion")
prefix = hint.intersection(pairs)
ext = extensions(prefix)
if 2 in ext:
    certify(ext[2], "canonical extension of suggested prefix, branch 2")

danger, paths = exact_prefix(prefix)
positive = {q for t, layer in P.items() for ij, q in layer.items()
            if ij in paths[t]}
positive.update(D[v] for v in danger)
positive.add(S[2])
def lit_true(lit):
    return (abs(lit) in positive) == (lit > 0)

print("unrestricted CNF:", nv, "variables,", len(F), "clauses;",
      "clauses violated by full phase assignment:",
      sum(not any(map(lit_true, clause)) for clause in F), flush=True)

with Minisat22(bootstrap_with=F) as solver:
    solver.set_phases([v if v in positive else -v for v in range(1, nv + 1)])
    solver.conf_budget(30000)
    sat = solver.solve_limited()
    print("unrestricted solve:", sat, solver.accum_stats(), flush=True)
    if sat is True:
        model = {v for v in solver.get_model() if v > 0}
        red = {ij for ij, q in E.items() if q in model}
        a = next(a for a, s in S.items() if s in model)
        chosen = extensions(red)[a]
        print("selected branch:", a, "red neighbours of 25:",
              [v for v in V if (v, 25) in chosen])
        assert certify(chosen, "reconstructed SAT witness") == (0, 0)
```
