```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
import numpy as np
from pysat.solvers import Solver

def copy_counts(red, k):
    n = len(red)
    A = np.triu(np.array(red, dtype=object), 1)
    cycles = int((A * np.linalg.matrix_power(A, k - 1)).sum())
    paths = sum(not (red[a][e] or red[b][e] or red[b][d] or red[c][d])
                for a, b, c, d, e in combinations(range(n), 5))
    return cycles, paths

def minimal(clauses):
    kept = {}
    for c in sorted(clauses, key=lambda x: (len(x), x)):
        if not any(sub in bucket for r, bucket in kept.items() if r < len(c)
                   for sub in combinations(c, r)):
            kept.setdefault(len(c), set()).add(c)
    return [c for bucket in kept.values() for c in sorted(bucket)]

def check_rup(cnf, proof):
    # For RUP additions, retaining deleted clauses preserves unit conflicts.
    with Solver(name="m22") as checker:
        for c in cnf:
            if checker.add_clause(c, no_return=False) is False:
                return "input unit conflict", 0
        checked = 0
        for line in list(proof) + ["0"]:
            words = line.split()
            if not words or words[0] == "d":
                continue
            assert words[-1] == "0"
            c = list(map(int, words[:-1]))
            consistent, _ = checker.propagate(assumptions=[-x for x in c])
            if consistent:
                return "unverified addition", (checked + 1, c)
            checked += 1
            if not c or checker.add_clause(c, no_return=False) is False:
                return "verified unit conflict", checked
        raise AssertionError("no contradiction")

def experiment(k):
    n = 4*k - 2
    V = range(n)
    low, high = list(range(8)), list(range(n-8, n))
    U, M = low + high, list(range(8, n-8))
    arc = high + low
    seed = [[min(abs(i-j), n-abs(i-j)) >= 4 for j in V] for i in V]
    print("k,N =", k, n, "seed (red MC, blue AP) =", copy_counts(seed, k), flush=True)

    pairs = list(combinations(U, 2))
    eid = {(a,b): i for i,(a,b) in enumerate(pairs, 1)}
    eid.update({(b,a): eid[a,b] for a,b in pairs})
    # Positive variable means red. -1 is frozen red, 0 frozen blue.
    entry = [[eid.get((a,b), -int(seed[a][b])) for b in V] for a in V]
    blue = set()
    for a,b,c,d,e in combinations(V, 5):
        row = (entry[a][e], entry[b][e], entry[b][d], entry[c][d])
        if -1 not in row:
            blue.add(tuple(sorted(x for x in row if x)))

    ret = {}
    for u in U:
        reach = {m for m in M if seed[u][m]}
        for t in range(1, k):
            for v in U:
                ret[u,v,t] = any(seed[m][v] for m in reach)
            reach = {j for j in M if any(i < j and seed[i][j] for i in reach)}

    red = set()
    middle = [[seed[i][j] for j in M] for i in M]
    if copy_counts(middle, k)[0]:
        red.add(())
    for h in range(1, k+1):
        for S in combinations(arc, h):
            if h < k and not ret[S[-1], S[0], k-h]:
                continue
            edges = list(zip(S, S[1:]))
            if h == k:
                edges.append((S[-1], S[0]))
            red.add(tuple(sorted(-eid[x] for x in edges)))

    R, B = minimal(red), minimal(blue)
    cnf = R + B
    text = "p cnf 120 %d\n" % len(cnf) + "".join(
        " ".join(map(str,c)) + " 0\n" for c in cnf)
    print("distinct (red,blue) clauses:", (len(red),len(blue)),
          "after subsumption:", (len(R),len(B)),
          "minimal red lengths:", sorted(Counter(map(len,R)).items()),
          "minimal blue lengths:", sorted(Counter(map(len,B)).items()),
          "DIMACS sha256:", sha256(text.encode()).hexdigest(), flush=True)

    with Solver(name="g4", bootstrap_with=cnf, with_proof=True) as solver:
        sat = solver.solve()
        print("SAT" if sat else "UNSAT", "k =", k, flush=True)
        if sat:
            model = set(solver.get_model())
            graph = [row[:] for row in seed]
            bits = 0
            flips = []
            for i,(a,b) in enumerate(pairs):
                r = i+1 in model
                graph[a][b] = graph[b][a] = r
                bits |= int(r) << i
                if r != seed[a][b]:
                    flips.append((a+1,b+1))
            counts = copy_counts(graph, k)
            print("120 red bits, lexicographic boundary pairs, LSB first:",
                  format(bits, "030x"), "1-based flips:", flips,
                  "independent (red MC, blue AP) =", counts, flush=True)
            assert counts == (0,0)
        else:
            proof = solver.get_proof() or []
            print("proof lines:", len(proof), "RUP check:", check_rup(cnf, proof),
                  flush=True)

for k in (9,10):
    experiment(k)
```
