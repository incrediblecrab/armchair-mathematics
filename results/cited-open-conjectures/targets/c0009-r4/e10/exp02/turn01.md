```python
from itertools import combinations
from math import comb
from pysat.solvers import Glucose4, Minisat22

N = 27

def experiment(p):
    keys = [(d, r) for d in range(1, N) for r in range(min(p, N - d))]
    var = {key: k for k, key in enumerate(keys, 1)}
    x = [[0] * N for _ in range(N)]
    for i, j in combinations(range(N), 2):
        x[i][j] = var[j - i, i % p]  # True means blue; no wraparound.

    clauses = set()
    representatives = 0
    for a in range(p):
        for b, c, d, e, f in combinations(range(a + 1, N), 5):
            representatives += 1
            shared = (x[a][f], x[b][e], x[c][d])
            clauses.add(tuple(sorted((*shared, x[b][f], x[c][e]))))
            clauses.add(tuple(sorted((*shared, x[a][e], x[b][d]))))
            perimeter = (x[a][b], x[b][c], x[c][d], x[d][e], x[e][f], x[a][f])
            clauses.add(tuple(sorted({-v for v in perimeter})))

    assert representatives == comb(N, 6) - comb(N - p, 6)
    assert len(keys) == {2: 51, 3: 75}[p]
    cnf = sorted(clauses, key=lambda clause: (len(clause), clause))
    print(f"p={p} variables={len(keys)} representatives={representatives} "
          f"raw_clauses={3 * representatives} distinct_clauses={len(cnf)}", flush=True)

    with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
        sat = solver.solve()
        print(f"p={p} {'SAT' if sat else 'UNSAT'}", flush=True)
        if sat:
            blue = {lit for lit in solver.get_model() if lit > 0}
        else:
            proof = solver.get_proof()

    if not sat:
        # Check each proof addition by reverse unit propagation, without a second SAT search.
        # Keeping deleted clauses is sound because all retained additions have been verified.
        with Minisat22(bootstrap_with=cnf) as checker:
            additions = 0
            for line in proof:
                words = line.split()
                if not words or words[0] == "d":
                    continue
                lits = list(map(int, words))
                assert lits[-1] == 0
                clause = lits[:-1]
                ok, _ = checker.propagate(assumptions=[-v for v in clause])
                if ok:
                    print(f"p={p} proof addition {additions + 1} not verified by RUP", flush=True)
                    return
                checker.add_clause(clause)
                additions += 1
            ok, _ = checker.propagate()
            print(f"p={p} RUP_verified={not ok} proof_additions={additions}", flush=True)
        return

    rows = ["".join("1" if var[d, r] in blue else "0"
                    for r in range(min(p, N - d))) for d in range(1, N)]
    print(f"p={p} blue_bits_by_length_1_to_26_residue_ascending={rows}", flush=True)
    B = [[False] * N for _ in range(N)]
    for i, j in combinations(range(N), 2):
        B[i][j] = B[j][i] = rows[j - i - 1][i % p] == "1"
    I = R = C = total = 0
    for vertices in combinations(range(N), 6):
        path = [vertices[k] for k in (0, 5, 1, 4, 2, 3)]
        reflected = [vertices[5 - k] for k in (0, 5, 1, 4, 2, 3)]
        I += all(not B[u][v] for u, v in zip(path, path[1:]))
        R += all(not B[u][v] for u, v in zip(reflected, reflected[1:]))
        C += all(B[vertices[k]][vertices[(k + 1) % 6]] for k in range(6))
        total += 1
    print(f"p={p} full_subsets={total} (I,R,C)={(I, R, C)}", flush=True)
    assert (total, I, R, C) == (296010, 0, 0, 0)

for period in (2, 3):
    experiment(period)
```
