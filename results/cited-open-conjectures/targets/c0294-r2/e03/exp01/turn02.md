```python
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from itertools import combinations, permutations
from fractions import Fraction
from pysat.solvers import Glucose4, Minisat22

work = Path("fivepartite-cert-f2xgh50p")
if not work.is_dir():
    work = Path(mkdtemp(prefix="fivepartite-verified-", dir="."))
print("Certificate directory:", work.resolve(), flush=True)

V = range(10)
arc = {}
for k, (u, v) in enumerate(((u, v) for u, v in combinations(V, 2)
                            if u//2 != v//2), 1):
    arc[u, v], arc[v, u] = k, -k

cases = [
    ("one", (2,), "928a0b75124d1e3d5df4218d96c4a74bdc5a4e27e02e5d52563dba409ab34f65"),
    ("same", (2, 3), "f4fe8cc42e4ea1c0219555140f5027e22f3e5bdac8395330c6f62c01ade0952e"),
    ("distinct", (2, 4), "903aed424567e62be9057c12f43451d6bc762f3a5c93ca4a5530dfc5b5097c80"),
]
for name, outs, cnf_hash in cases:
    fixed = {arc[0, j] if j in outs else arc[j, 0] for j in range(2, 10)}
    clauses = [[x] for x in sorted(fixed)]
    def forbid_all(literals):
        if not any(-x in fixed for x in literals):
            clauses.append([-x for x in literals if x not in fixed])

    for v in range(1, 10):
        for six in combinations([u for u in V if u//2 != v//2], 6):
            forbid_all([arc[v, u] for u in six])
            forbid_all([arc[u, v] for u in six])
    degree_count = len(clauses) - 8

    for order in permutations(range(1, 10)):
        if order[0] not in outs or order[-1] in outs or order[-1] == 1:
            continue
        walk = (0,) + order + (0,)
        pairs = tuple(zip(walk, walk[1:]))
        if all(e in arc for e in pairs):
            forbid_all([arc[e] for e in pairs])

    data = (f"p cnf 40 {len(clauses)}\n" +
            "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)).encode()
    assert sha256(data).hexdigest() == cnf_hash
    cnf_path = work / (name + ".cnf")
    if cnf_path.exists():
        assert cnf_path.read_bytes() == data
    else:
        cnf_path.write_bytes(data)
    proof_path = work / (name + ".drat")
    if not proof_path.exists():
        with Glucose4(bootstrap_with=clauses, with_proof=True) as s:
            assert s.solve() is False
            proof_path.write_bytes(("\n".join(s.get_proof()) + "\n").encode())

    # Independently check additions by unit propagation, not a second SAT search.
    # Ignoring deletions is sound: all retained clauses have already been justified.
    proof = proof_path.read_bytes()
    additions = deletions = empty = 0
    with Minisat22(bootstrap_with=clauses) as check:
        consistent = True
        for line_num, line in enumerate(proof.splitlines(), 1):
            if line.startswith(b"d "):
                deletions += 1
                continue
            c = list(map(int, line.split()))
            assert c.pop() == 0 and all(1 <= abs(x) <= 40 for x in c)
            if consistent:
                ok, _ = check.propagate(assumptions=[-x for x in c])
                assert not ok, (name, "failed RUP", line_num, c)
                consistent = check.add_clause(c, no_return=False)
            additions += 1
            empty += int(not c)
    assert empty and not consistent
    print(name, "verified UNSAT; degree/cycle clauses:", degree_count,
          len(clauses)-8-degree_count, "RUP additions/deletions/empty:",
          (additions, deletions, empty), "DRAT sha256:", sha256(proof).hexdigest(),
          flush=True)

mean_bound = 10 * Fraction(236, 6**4)
good = 6**5 * (1 - mean_bound/2)
assert good == 696
print("Expected score at most", mean_bound,
      "; guaranteed score <= 1 subsets:", good, "of", 6**5)
```
