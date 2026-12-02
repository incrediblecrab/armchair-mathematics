```python
from itertools import combinations, combinations_with_replacement
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose3, Minisat22

# Check all defect locations at once, without using symmetry. Independently
# generate lifting bases by integer determinant, and check the UNSAT proof.
P = lambda r: 2*r + 1
F = lambda r: 2*r + 2
base = [[-P(0)]] + [[-F(r), P(r)] for r in range(32)]
defects = []
for r in range(2, 32, 2):
    d = 64 + r//2
    defects.append(d)
    base.extend([[-d, P(r)], [-d, -F(r)]])
base.append(defects)
top = max(defects)
for parity, weight in [(0, 20), (1, 21)]:
    lits = [v(r) for r in range(parity, 32, 2) for v in (P, F)]
    enc = CardEnc.equals(lits=lits, bound=weight, top_id=top,
                         encoding=EncType.seqcounter)
    base.extend(enc.clauses)
    top = enc.nv

forms = ((1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1), (0,1,1), (1,1,1))
def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))
bases = [I for I in combinations(range(7), 3) if det(*(forms[i] for i in I)) % 2]

# Try degenerate projected triples first, to find a simpler certificate.
groups = [set() for _ in range(3)]
nt = [0]*3
for g in combinations_with_replacement(range(1,32), 3):
    R = [sum(a*b for a,b in zip(u,g)) % 32 for u in forms]
    if 0 in R:
        continue
    j = len(set(g))-1
    nt[j] += 1
    for I in bases:
        full = {R[i] for i in range(7) if i not in I}
        clause = tuple(sorted(-F(r) if r in full else -P(r) for r in set(R)))
        groups[j].add(clause)

cuts = set()
for j, group in enumerate(groups):
    cuts.update(group)
    cnf = base + sorted(cuts, key=lambda c: (len(c), c))
    with Glucose3(bootstrap_with=cnf, with_proof=True) as s:
        s.conf_budget(150000)
        ans = s.solve_limited()
        print("max distinct low generators, triples, cuts, status:",
              j+1, sum(nt[:j+1]), len(cuts),
              {True:"SAT", False:"UNSAT", None:"budget exhausted"}[ans], flush=True)
        if ans is not False:
            continue
        proof = s.get_proof()
    # Ignore deletion hints. For each new clause C, unit propagation on
    # the previous clauses and the negation of C must give a conflict.
    checked = 0
    with Minisat22(bootstrap_with=cnf) as checker:
        for line in list(proof) + ["0"]:
            t = line.split()
            if not t or t[0] == "d":
                continue
            assert t[-1] == "0"
            c = list(map(int, t[:-1]))
            ok, _ = checker.propagate(assumptions=[-v for v in c])
            assert not ok, ("not reverse-unit-propagating", checked, c)
            checked += 1
            if not c:
                break
            checker.add_clause(c)
    print("verified reverse-unit-propagation steps through empty clause:", checked,
          "initial variables and clauses:", top, len(cnf), flush=True)
    break
```
