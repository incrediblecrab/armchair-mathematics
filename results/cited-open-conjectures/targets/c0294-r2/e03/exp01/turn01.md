```python
from itertools import combinations, combinations_with_replacement, permutations
from fractions import Fraction
from math import comb
from functools import lru_cache
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

weights = {}
for a in combinations_with_replacement(range(5), 4):
    if sum(a) != 8:
        continue
    p = [1]
    for b in a:
        q = [comb(b, j) * comb(4-b, 2-j) for j in range(3)]
        t = [0] * (len(p) + 2)
        for i, n in enumerate(p):
            for j, m in enumerate(q):
                t[i+j] += n*m
        p = t
    assert sum(p) == 6**4 and p == p[::-1]
    weights[a] = sum(n * (int(min(x, 8-x) <= 2) + int(x in (0, 8)))
                     for x, n in enumerate(p))
print("profile score numerators over 1296:", weights)
w = max(weights.values())
print("maximizers:", [a for a in weights if weights[a] == w],
      "conditional maximum:", Fraction(w, 6**4),
      "total bound:", 20 * Fraction(2, 4) * Fraction(w, 6**4), flush=True)

V = range(10)
edges = [(i, j) for i, j in combinations(V, 2) if i//2 != j//2]
assert len(edges) == 40
arc = {}
for e, (i, j) in enumerate(edges, 1):
    arc[i, j], arc[j, i] = e, -e

work = Path(mkdtemp(prefix="fivepartite-cert-", dir="."))
print("artifact directory:", work.resolve(), flush=True)

def certificate(model, outs):
    adj = [set() for _ in V]
    for lit, (i, j) in enumerate(edges, 1):
        if lit not in model:
            assert -lit in model
            i, j = j, i
        adj[i].add(j)
    deg = [len(s) for s in adj]
    assert adj[0] == set(outs) and all(3 <= d <= 5 for d in deg[1:])
    @lru_cache(None)
    def paths(mask, last):
        if mask == 1:
            return int(last == 0)
        if last == 0:
            return 0
        prev = mask ^ (1 << last)
        return sum(paths(prev, x) for x in V if (prev >> x) & 1 and last in adj[x])
    endings = [paths(1023, i) for i in V]
    cycles = sum(endings[i] for i in V if 0 in adj[i])
    assert cycles == 0
    return {"out": [sorted(s) for s in adj], "outdegrees": deg,
            "spanning_paths_from_0_by_end": endings, "cycles": cycles}

for name, outs in [("one", (2,)), ("same", (2, 3)), ("distinct", (2, 4))]:
    start = monotonic()
    fixed = {arc[0, j] if j in outs else -arc[0, j] for j in range(2, 10)}
    clauses = [[x] for x in sorted(fixed)]
    for v in range(1, 10):
        row = [arc[v, j] for j in V if (v, j) in arc]
        for six in combinations(row, 6):
            for sign in (-1, 1):
                c = [sign*x for x in six]
                if not any(x in fixed for x in c):
                    clauses.append([x for x in c if -x not in fixed])
    ndeg = len(clauses) - 8
    for first in outs:
        for tail in permutations(j for j in range(1, 10) if j != first):
            if tail[-1] < 2 or tail[-1] in outs:
                continue
            seq = (first,) + tail
            pairs = list(zip(seq, seq[1:]))
            if all((i, j) in arc for i, j in pairs):
                clauses.append([-arc[i, j] for i, j in pairs])
    cnf = f"p cnf 40 {len(clauses)}\n" + "".join(
        " ".join(map(str, c)) + " 0\n" for c in clauses)
    (work / f"{name}.cnf").write_bytes(cnf.encode())
    print(name, "degree clauses:", ndeg, "cycle clauses:", len(clauses)-8-ndeg,
          "CNF sha256:", sha256(cnf.encode()).hexdigest(), flush=True)
    with Solver(name="g4", bootstrap_with=clauses, with_proof=True) as s:
        s.conf_budget(8000)
        result = s.solve_limited()
        print(name, {True:"SAT", False:"UNSAT", None:"budget exhausted"}[result],
              s.accum_stats(), "seconds:", round(monotonic()-start, 2), flush=True)
        if result is True:
            print("LOCAL OBSTRUCTION", certificate(set(s.get_model()), outs), flush=True)
        elif result is False:
            proof = s.get_proof()
            assert proof and "0" in proof
            data = ("\n".join(proof) + "\n").encode()
            (work / f"{name}.drat").write_bytes(data)
            print("proof lines:", len(proof), "sha256:", sha256(data).hexdigest(),
                  flush=True)
```
