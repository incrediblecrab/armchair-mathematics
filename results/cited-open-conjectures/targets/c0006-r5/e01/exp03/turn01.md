```python
from collections import Counter
from itertools import combinations, pairwise
from math import comb
from pysat.solvers import Glucose4, Minisat22

def seed_colouring(k):
    blocks = []
    start = 1
    for size in [2] + [3] * (k - 2) + [2]:
        blocks.append(tuple(range(start, start + size)))
        start += size
    blue = {e for block in blocks for e in combinations(block, 2)}
    source = 1
    for block in blocks[1:-1]:
        blue.update((source, v) for v in block[:2])
        source = block[-1]
    u, v = blocks[-1]
    blue.update([(source, v), (1, u), (2, u), (2, v)])
    return blue

def clauses(k, vertices, edge):
    for a, b, c, d in combinations(vertices, 4):
        yield [-edge[a, d], -edge[b, d], -edge[b, c]]
    for t in combinations(vertices, k):
        yield [edge[p] for p in pairwise(t)] + [edge[t[0], t[-1]]]

def audit(k, vertices, blue):
    blue_paths = sum(
        (a, d) in blue and (b, d) in blue and (b, c) in blue
        for a, b, c, d in combinations(vertices, 4)
    )
    endpoints = Counter()
    for t in combinations(vertices, k):
        if all(p not in blue for p in pairwise(t)):
            endpoints[t[0], t[-1]] += 1
    red_cycles = sum(n for p, n in endpoints.items() if p not in blue)
    return blue_paths, red_cycles, sorted(endpoints.items())

def check_rup(k, vertices, edge, proof):
    # Keeping deleted clauses is sound: each retained clause was already proved.
    with Minisat22(bootstrap_with=clauses(k, vertices, edge)) as checker:
        for i, line in enumerate(proof):
            words = line.split()
            if words[0] == "d":
                continue
            assert words[-1] == "0"
            clause = list(map(int, words[:-1]))
            consistent, _ = checker.propagate(assumptions=[-x for x in clause])
            if consistent:
                raise ValueError(f"Proof addition {i} did not pass RUP")
            checker.add_clause(clause)
        assert not checker.propagate()[0]

for k, n in [(8, 22), (9, 25)]:
    vertices = range(1, n + 1)
    edge = {p: i for i, p in enumerate(combinations(vertices, 2), 1)}
    seed = seed_colouring(k)
    with Glucose4(with_proof=True) as solver:
        for clause in clauses(k, vertices, edge):
            solver.add_clause(clause)
        # Phase preferences only: no edge is fixed and no colouring is excluded.
        solver.set_phases([i if p in seed else -i for p, i in edge.items()])
        sat = solver.solve()
        print(f"k={k} N={n} clauses={comb(n, 4)}+{comb(n, k)} SAT={sat}", flush=True)
        if not sat:
            check_rup(k, vertices, edge, solver.get_proof())
            print("Independently checked UNSAT", flush=True)
            continue
        positive = {x for x in solver.get_model() if x > 0}
        model = {p for p, i in edge.items() if i in positive}

    for label, blue in ([("seed = SAT model", seed)] if seed == model else
                        [("seed", seed), ("SAT model", model)]):
        paths, cycles, endpoints = audit(k, vertices, blue)
        print(label, "blue edges:", len(blue), "blue AP4:", paths,
              "red MC:", cycles, "red k-path counts by endpoints:", endpoints,
              flush=True)
        if label == "seed" and (paths or cycles):
            continue
        assert (paths, cycles) == (0, 0)
```
