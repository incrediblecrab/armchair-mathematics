```python
from itertools import combinations
from math import comb
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose3, Minisat22

pool, F = IDPool(), CNF()
v = pool.id
n, L = 13, 9
rows = [[v() for _ in range(L)] for _ in range(n)]
edges = list(combinations(range(n), 2))
projections = list(combinations(range(L), 5))
disjoint = [(i, j) for i, j in combinations(range(len(edges)), 2)
            if set(edges[i]).isdisjoint(edges[j])]

# Literal encoding of the negation. No row-distinctness constraint.
diff, near, three = [], [], []
for i, j in edges:
    ds = []
    for a, b in zip(rows[i], rows[j]):
        z = v()
        F.extend([[a, b, -z], [-a, -b, -z], [a, -b, z], [-a, b, z]])
        ds.append(z)
    diff.append(ds)
    flags = [v(), v(), v()]  # folded Hamming distance <=2, 3, or 4
    near.append(flags[0])
    three.append(flags[1])
    F.extend([[-a, -b] for a, b in combinations(flags, 2)])
    for m in range(512):
        d = min(m.bit_count(), 9 - m.bit_count())
        F.append([(-x if m >> k & 1 else x) for k, x in enumerate(ds)]
                 + [flags[0 if d <= 2 else d - 2]])

for S in projections:
    hits = []
    for ds in diff:
        h = v()
        hits.append(h)
        F.append([ds[k] for k in S] + [h])
        F.append([-ds[k] for k in S] + [h])
    # Equivalent to at most one nonsingleton bucket, of size at most three.
    F.extend([[-hits[i], -hits[j]] for i, j in disjoint])

short = v()
F.append([-short] + near)
F.extend([[-x, short] for x in near])

# Exact unary count of distance-three pairs, saturated at 20.
one = v()
F.append([one])
out = [one] + [-one] * 20
for x in three:
    nxt = [one]
    for k in range(1, 21):
        a, b, z = out[k], out[k-1], v()
        F.extend([[-a, z], [-b, -x, z], [-z, a, b], [-z, a, x]])
        nxt.append(z)
    out = nxt
base_clauses = len(F.clauses)

# Verified counting cuts for the case with no short pair.
# If three rows collide on S, orient them identically on S and translate
# one to zero. Their other four bits cannot all have pair distances >=3.
assert not any(min(a.bit_count(), b.bit_count(), (a ^ b).bit_count()) >= 3
               for a, b in combinations(range(1, 16), 2))
inc = {}
for d in (3, 4):
    masks = [sum(1 << k for k in S) for S in projections]
    vals = {sum((m & s) in (0, s) for s in masks)
            for m in range(512) if min(m.bit_count(), 9-m.bit_count()) == d}
    assert len(vals) == 1
    inc[d] = vals.pop()
E = len(edges)
upper = max(t for t in range(E+1) if inc[3]*t + inc[4]*(E-t) <= len(projections))
# tr((XX')^2) = tr((X'X)^2) >= L*n^2 from the column diagonal.
lower = min(t for t in range(E+1)
            if n*L**2 + 2*(9*t + E-t) >= L*n**2)
assert (lower, upper) == (20, 9)
core = [[short, out[lower]], [short, -out[upper+1]], [-out[lower], out[upper+1]]]

# If a short pair exists, orient it identically on seven columns.
# Any two of the other eleven must differ in 3 or 4 of those columns:
# otherwise they collide on five of them, disjointly from the short pair.
# Translate one of the eleven to zero, then orient the remaining ten to
# weight three. Their pair distances are even, hence four: intersections
# have size one. This necessary SAT subproblem includes short pairs of
# distance zero, so repeated or antipodal full rows are covered.
triples = list(combinations(range(7), 3))
sel = [v() for _ in triples]
card = CardEnc.atleast(sel, bound=10, vpool=pool, encoding=EncType.seqcounter)
core.extend([[-short] + c for c in card.clauses])
for i, j in combinations(range(len(sel)), 2):
    if len(set(triples[i]).intersection(triples[j])) != 1:
        core.append([-short, -sel[i], -sel[j]])

F.extend(core)
with Glucose3(bootstrap_with=core, with_proof=True) as g:
    assert g.solve() is False
    proof = g.get_proof() or []

# Independently check every proof addition by reverse unit propagation.
# Keeping deleted clauses is valid for a RUP replay. The checked core is
# a subset of the full strengthened CNF, so its refutation suffices.
checked = 0
with Minisat22(bootstrap_with=core) as checker:
    for line in [*proof, "0"]:
        if line.startswith("d "):
            continue
        c = list(map(int, line.split()))
        assert c.pop() == 0
        ok, _ = checker.propagate(assumptions=[-x for x in c])
        assert not ok, ("non-RUP clause", c)
        checker.add_clause(c)
        checked += 1
        if not c:
            break

print("13-row negation: UNSAT; checked RUP additions including empty clause:", checked)
print("base clauses:", base_clauses, "strengthened clauses:", len(F.clauses))
print("short pair: 10 triples require", 10*comb(3, 2), "distinct column pairs; available:", comb(7, 2))
print("no short pair: projection incidences by distance:", inc,
      "distance-three pair count must be >=", lower, "and <=", upper)
```
