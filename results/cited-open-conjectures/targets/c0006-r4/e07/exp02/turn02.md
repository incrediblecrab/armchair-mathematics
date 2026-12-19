```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import hashlib
import importlib.util
import tempfile
from pysat.formula import CNF
from pysat.solvers import Minisat22

work = Path("/tmp/mc8-ap5-cut-6r5tdded")
spec = importlib.util.spec_from_file_location("cut_experiment", work / "experiment.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

cuts = CNF(from_file=str(work / "separated.cnf")).clauses
original = CNF(from_file=str(work / "r0.cnf")).clauses
assert original == m.base + cuts + m.paths  # no fixed-span units in this run

# Decode every dynamically chosen clause into the paper's ordered cycle.
by_id = {v: p for p, v in m.B.items()}
distinct = set()
for c in cuts:
    edges = [by_id[x] for x in c]
    vs = sorted({i for e in edges for i in e})
    assert len(vs) == len(edges) == 8
    assert set(edges) == set(zip(vs, vs[1:])) | {(vs[0], vs[-1])}
    distinct.add(tuple(vs))
print("decoded cycle clauses:", len(cuts), "distinct:", len(distinct), flush=True)

# Check the path accelerator independently, using triples and clockwise distances.
N = 30
cw = lambda a, b: (b-a) % N
expected = Counter()
for a in range(N):
    for b in range(N):
        for c in range(N):
            d, u = cw(a,c), cw(a,b)
            if not 0 < u < d:
                continue
            for h in (2,3,4):
                if h-1 <= u and d <= N-8+h:
                    expected[tuple(sorted((-m.P[h-1,a,u], m.edge(b,c), m.P[h,a,d])))] += 1
for a,b in combinations(range(N),2):
    if min(cw(a,b),cw(b,a)) >= 4:
        expected[tuple(sorted((-m.P[4,a,cw(a,b)], -m.P[4,b,cw(b,a)])))] += 1
assert expected == Counter(tuple(sorted(c)) for c in m.paths)
print("independently reconstructed clockwise path clauses:", sum(expected.values()), flush=True)

# A canonical t_i is the last column in which i is blue but not the minimum,
# or i if none. Its equality column, if present, is already blue. Thus the
# saturation clause does not even require recolouring with this choice.
small = range(6)
pp = list(combinations(small,2))
quints = list(combinations(small,5))
valid = 0
for mask in range(1 << len(pp)):
    blue = {p for k,p in enumerate(pp) if mask >> k & 1}
    avoid = not any({(a,e),(b,e),(b,d),(c,d)} <= blue for a,b,c,d,e in quints)
    cols = [[i for i in range(j) if (i,j) in blue] for j in small]
    L = [min(col, default=6) for col in cols]
    U = [max(col, default=-1) for col in cols]
    t = [max([i] + [j for j in range(i+1,6) if (i,j) in blue and L[j]<i])
         for i in small]
    filled = {(i,j) for i,j in pp if L[j]<=i<=U[j] and
              (j==t[i] or (j<t[i] and i==U[j]) or (j>t[i] and i==L[j]))}
    assert (filled == blue) == avoid
    valid += avoid
print("canonical cut check on all 32768 six-vertex graphs:", valid, "AP5-free", flush=True)

# Rebase the proof on the deterministic formula WITHOUT any separated clauses.
# Each separated clause must itself pass reverse unit propagation (RUP).
# Ignore deletions: retaining an already justified clause preserves soundness.
out = Path(tempfile.mkdtemp(prefix="verified-", dir=work))
cnf = CNF(from_clauses=m.base + m.paths)
cnf.to_file(str(out / "base.cnf"))
counts = Counter()
with Minisat22(bootstrap_with=cnf.clauses) as checker, (out / "proof.rup").open("w") as trace:
    root_conflict = False
    def check_add(c, kind):
        global root_conflict
        if not root_conflict:
            consistent, _ = checker.propagate(assumptions=[-x for x in c])
            if consistent:
                raise AssertionError(("not RUP", kind, dict(counts), c))
            root_conflict = not checker.add_clause(c, no_return=False)
        trace.write(" ".join(map(str, [*c,0])) + "\n")
        counts[kind] += 1

    for c in cuts:
        check_add(c, "cycle lemmas")
    got_empty = False
    with (work / "r0.drup").open() as proof:
        for line in proof:
            toks = line.split()
            if not toks:
                continue
            if toks[0] == "d":
                counts["ignored deletions"] += 1
                continue
            xs = list(map(int,toks))
            assert xs[-1] == 0 and 0 not in xs[:-1]
            check_add(xs[:-1], "solver additions")
            if len(xs) == 1:
                got_empty = True
                break
    if not got_empty:
        check_add([], "explicit final empty")
    assert root_conflict

print("VERIFIED unrestricted contradiction:", dict(counts), flush=True)
print("deterministic CNF:", cnf.nv, "variables,", len(cnf.clauses), "clauses", flush=True)
print("certificate directory:", out)
for name in ("base.cnf","proof.rup"):
    data = (out / name).read_bytes()
    print(name, "bytes", len(data), "sha256", hashlib.sha256(data).hexdigest())
```
