```python
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from zipfile import ZipFile, ZIP_DEFLATED
from pysat.solvers import Glucose3, Minisat22

def x(w, a):
    return 4*w + a + 1

def instance(t, d):
    n = 6*t
    rim = [(i, (i+1) % n) for i in range(n)]
    rim += [(n+i, n+(i+t) % n) for i in range(n)]
    spokes = [(i, n+i) for i in range(n)]
    N = [[] for _ in range(2*n)]
    for w, z in rim + spokes:
        N[w].append(z)
        N[z].append(w)
    assert all(len(set(ns)) == 3 for ns in N)

    F = []
    for w, ns in enumerate(N):
        labels = [x(w, a) for a in range(4)]
        F.append(labels)
        F.extend([-p, -q] for p, q in combinations(labels, 2))
        for c in (1, 2, 3):
            F.append([-x(w, 0)] + [x(z, c) for z in ns])
    for i, j in spokes:
        p, q = x(i, 0), x(j, 0)
        F.extend([[-p], [-q]] if i in (0, d) else [[p, q], [-p, -q]])
    assert len(F) == 22*n

    # These are proof steps, NOT input clauses. Under w=z=0, fixing
    # another neighbor's label forces two colors onto the remaining one.
    prefix = []
    for w, z in rim:
        y = next(y for y in N[w] if y != z)
        pair = [-x(w, 0), -x(z, 0)]
        prefix.extend(pair + [-x(y, a)] for a in range(4))
        prefix.append(pair)
    for w, ns in enumerate(N):
        for y, z in combinations(ns, 2):
            for c in (1, 2, 3):
                prefix.append([-x(w, 0), -x(y, c), -x(z, c)])
    return F, prefix

def check_rup(F, proof, nv):
    # Independent checker: a fresh MiniSat 2.2 engine supplies only
    # Boolean unit propagation. No solve call, learning, or producer state.
    if not proof or proof[-1] != []:
        raise ValueError("missing final empty clause")
    with Minisat22() as up:
        consistent = True
        for clause in F:
            if consistent:
                consistent = up.add_clause(clause, no_return=False)
        for k, clause in enumerate(proof, 1):
            if any(not 1 <= abs(p) <= nv for p in clause):
                raise ValueError(("invalid literal", k, clause))
            if consistent:
                no_conflict, _ = up.propagate(assumptions=[-p for p in clause])
                if no_conflict:
                    raise ValueError(("not RUP", k, clause))
                consistent = up.add_clause(clause, no_return=False)
        if consistent:
            raise ValueError("empty clause did not close the proof")

def sat_certificate(t, d, model):
    n = 6*t
    positive = {p for p in model if p > 0}
    labels = []
    for w in range(2*n):
        a, = [a for a in range(4) if x(w, a) in positive]
        labels.append(a)
    u, v = labels[:n], labels[n:]
    assert {i for i in range(n) if u[i] and v[i]} == {0, d}
    weight = sum(a != 0 for a in labels)
    assert weight == n+2
    checked = 0
    for i in range(n):
        if not u[i]:
            assert {u[(i-1) % n], u[(i+1) % n], v[i]} == {1, 2, 3}
            checked += 1
        if not v[i]:
            assert {v[(i-t) % n], v[(i+t) % n], u[i]} == {1, 2, 3}
            checked += 1
    assert checked == 2*n-weight
    print("VERIFIED SAT", "t", t, "d", d, "weight", weight,
          "zeros checked", checked, "\nu =", u, "\nv =", v, flush=True)

def encode(clauses):
    return "".join(" ".join(map(str, (*c, 0))) + "\n" for c in clauses).encode("ascii")

out = Path(mkdtemp(prefix="petersen-rup-"))
print("Certificate directory:", out, flush=True)
for t in (3, 9, 15):
    nv = 48*t
    manifest = sha256()
    lengths = []
    with ZipFile(out / f"t{t}.zip", "x", ZIP_DEFLATED) as archive:
        for d in range(1, 3*t+1):
            F, prefix = instance(t, d)
            with Glucose3(bootstrap_with=F + prefix, with_proof=True) as producer:
                if producer.solve():
                    sat_certificate(t, d, producer.get_model())
                    raise SystemExit
                raw = producer.get_proof()
            proof = list(prefix)
            for line in raw:
                fields = line.split()
                if not fields or fields[0] == "d":
                    continue  # Retaining clauses preserves every RUP implication.
                ints = list(map(int, fields))
                if ints[-1] != 0 or 0 in ints[:-1]:
                    raise ValueError(("malformed trace", t, d, line))
                proof.append(ints[:-1])
            if proof[-1] != []:
                proof.append([])  # Accepted only if the checker derives conflict.
            check_rup(F, proof, nv)
            cnf = f"p cnf {nv} {len(F)}\n".encode() + encode(F)
            rup = encode(proof)
            for ext, data in (("cnf", cnf), ("rup", rup)):
                name = f"t{t}-d{d}.{ext}"
                archive.writestr(name, data)
                manifest.update(name.encode() + b"\0" + sha256(data).digest())
            lengths.append(len(proof))
            if d % 9 == 0:
                print(f"t={t}: checked gaps 1..{d}", flush=True)
    print(f"t={t} weight={6*t+2} verified_UNSAT={len(lengths)}/{3*t}"
          f" vars={nv} input_clauses={len(F)} RUP_additions={sum(lengths)}"
          f" min/max={min(lengths)}/{max(lengths)} manifest_sha256={manifest.hexdigest()}",
          flush=True)
```
