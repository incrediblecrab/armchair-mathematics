```python
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

out = Path(mkdtemp(prefix="fivepartite-grid-"))
V = range(5)
pairs = list(combinations(V, 2))
orders = list(permutations(V))
arcs, paths = [], []
for mask in range(1 << len(pairs)):
    E = frozenset((a, b) if mask >> i & 1 else (b, a)
                  for i, (a, b) in enumerate(pairs))
    if any(sum(a == v for a, b in E) != 2 for v in V):
        continue
    arcs.append(E)
    paths.append(frozenset((p[0], p[-1]) for p in orders
                           if all(e in E for e in zip(p, p[1:]))))
assert len(arcs) == len(set(arcs)) == 24
print("Hamilton-path endpoint pairs per orientation:",
      dict(Counter(map(len, paths))), flush=True)

# The vertex (i,j) is the intersection of row i and connector j.
# Thus labels on a row are connector indices; labels on a connector are row indices.
# Normalize row 0 and connector 0 independently, fixing their intersection.
canonical = frozenset((a, b) for a in V for b in V if (b-a) % 5 in (1, 2))
fix0 = [p for p in orders if p[0] == 0]
assert {frozenset((p[a], p[b]) for a, b in canonical) for p in fix0} == set(arcs)
canon = arcs.index(canonical)

cnf = []
nvar = 0
def new():
    global nvar
    nvar += 1
    return nvar

sel = [[new() for E in arcs] for line in range(10)]
for s in sel:
    cnf.append(s)
    cnf.extend([-a, -b] for a, b in combinations(s, 2))
path = {(i, a, b): new() for i in V for a, b in permutations(V, 2)}
edge = {(j, a, b): new() for j in V for a, b in pairs}
def arc(j, a, b):
    return edge[j, a, b] if a < b else -edge[j, b, a]

for (i, a, b), z in path.items():
    for t, P in enumerate(paths):
        cnf.append([-sel[i][t], z if (a,b) in P else -z])
for (j, a, b), z in edge.items():
    for t, E in enumerate(arcs):
        cnf.append([-sel[5+j][t], z if (a,b) in E else -z])

n_before = len(cnf)
for i, j, k in permutations(V, 3):
    if i != min(i,j,k):
        continue
    for a, b, c in permutations(V, 3):
        # a joins i->j, b joins j->k, c joins k->i.
        cnf.append([-path[i,c,a], -arc(a,i,j), -path[j,a,b],
                    -arc(b,j,k), -path[k,b,c], -arc(c,k,i)])
assert len(cnf) - n_before == 1200
cnf += [[sel[0][canon]], [sel[5][canon]]]
dimacs = "p cnf %d %d\n" % (nvar,len(cnf)) + "".join(
    " ".join(map(str,C))+" 0\n" for C in cnf)
(out/"grid.cnf").write_text(dimacs)
print("normalized CNF:", nvar, len(cnf), "sha256", sha256(dimacs.encode()).hexdigest(),
      "artifacts", out, flush=True)

start = monotonic()
with Glucose4(bootstrap_with=cnf, with_proof=True) as s:
    s.conf_budget(250000)
    result = s.solve_limited()
    print("SAT result:", result, "statistics:", s.accum_stats(),
          "seconds:", round(monotonic()-start,2), flush=True)
    if result is True:
        model = set(s.get_model())
        choice = [next(t for t,x in enumerate(opts) if x in model) for opts in sel]
        witness_count = sum(
            (c,a) in paths[choice[i]] and (i,j) in arcs[choice[5+a]]
            and (a,b) in paths[choice[j]] and (j,k) in arcs[choice[5+b]]
            and (b,c) in paths[choice[k]] and (k,i) in arcs[choice[5+c]]
            for i,j,k in permutations(V,3) if i == min(i,j,k)
            for a,b,c in permutations(V,3))
        assert witness_count == 0
        print("ten-line arc masks, rows then connectors:",
              [sum(1<<l for l,e in enumerate(pairs) if e in arcs[t]) for t in choice])
    elif result is False:
        proof = s.get_proof() or []
if result is False:
    prooftext = "\n".join(proof)+"\n"
    (out/"grid.drat").write_text(prooftext)
    # Independent RUP replay: assume each added clause false and require a
    # unit-propagation conflict. Keeping deleted clauses is sound for RUP.
    additions = deletions = 0
    empty = False
    with Minisat22(bootstrap_with=cnf) as checker:
        for line in proof + ["0"]:
            words = line.split()
            if not words:
                continue
            if words[0] == "d":
                deletions += 1
                continue
            assert words[-1] == "0"
            C = list(map(int,words[:-1]))
            ok, _ = checker.propagate(assumptions=[-x for x in C])
            if ok:
                raise RuntimeError(f"non-RUP addition {additions+1}: {C}")
            checker.add_clause(C)
            additions += 1
            if not C:
                empty = True
                break
    assert empty
    print("RUP verified through empty clause:", additions, "additions;",
          deletions, "deletions ignored; proof sha256", sha256(prooftext.encode()).hexdigest())
```
