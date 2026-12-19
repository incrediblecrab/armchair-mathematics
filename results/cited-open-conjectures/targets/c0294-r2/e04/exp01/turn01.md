```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from fractions import Fraction
from math import comb, ceil
from pathlib import Path
from tempfile import mkdtemp
import gzip
from pysat.solvers import Glucose3, Minisat22

out = Path(mkdtemp(prefix="five-pairs-W2-", dir="."))
print("Certificate directory:", out, flush=True)

V = tuple(range(10))
edges = [(i, j) for i, j in combinations(V, 2) if i // 2 != j // 2]
assert len(edges) == 40
arc = [[0] * 10 for _ in V]
for n, (i, j) in enumerate(edges, 1):
    arc[i][j], arc[j][i] = n, -n
nbr = [tuple(j for j in V if arc[i][j]) for i in V]

def mask(lits):
    return sum(1 << (l - 1) for l in lits if l > 0)

orders = []
for tail in permutations(V[1:]):
    p = (0,) + tail + (0,)
    s = tuple(arc[i][j] for i, j in zip(p, p[1:]))
    if 0 not in s:
        block = tuple(-l for l in s)
        orders.append((mask(s), mask(block), block))
print("Class-compatible directed cyclic orders rooted at 0:", len(orders), flush=True)

def stars(t, same_direction, a, b):
    # a is the outneighbor pair of 0; b is the low-direction pair of t.
    f = {arc[0][j] if j in a else -arc[0][j] for j in nbr[0]}
    f.update(arc[t][j] if ((j in b) == same_direction) else -arc[t][j]
             for j in nbr[t])
    return f

def orbit_reps(t, same_direction):
    raw = set()
    for a, b in product(combinations(nbr[0], 2), combinations(nbr[t], 2)):
        f = stars(t, same_direction, a, b)
        if all(-l not in f for l in f):
            raw.add((a, b))
    # Fix the exceptional vertices and their partners pointwise.
    free_pairs = tuple(range(1 if t == 1 else 2, 5))
    group = []
    for dest in permutations(free_pairs):
        for flips in product(range(2), repeat=len(dest)):
            g = list(V)
            for x, y, flip in zip(free_pairs, dest, flips):
                g[2*x], g[2*x+1] = 2*y+flip, 2*y+1-flip
            group.append(g)
    remaining = raw.copy()
    reps = []
    while remaining:
        a, b = min(remaining)
        orbit = {(tuple(sorted(g[j] for j in a)), tuple(sorted(g[j] for j in b)))
                 for g in group}
        assert orbit <= remaining
        remaining -= orbit
        reps.append((a, b, len(orbit)))
    assert sum(m for _, _, m in reps) == len(raw)
    return reps

def ordinary_degrees(t):
    clauses = []
    for i in V:
        if i not in (0, t):
            # Neither six outgoing nor six incoming arcs are allowed.
            for six in combinations((arc[i][j] for j in nbr[i]), 6):
                clauses.extend((six, tuple(-l for l in six)))
    return clauses

def check_rup(cnf, additions):
    # Independent engine, unit propagation only; keeping deleted clauses is sound.
    with Minisat22() as checker:
        root_conflict = False
        for c in cnf:
            if not checker.add_clause(c, no_return=False):
                root_conflict = True
                break
        for n, c in enumerate(additions, 1):
            if not root_conflict:
                consistent, _ = checker.propagate(assumptions=[-l for l in c])
                if consistent:
                    raise AssertionError(("non-RUP addition", n, c))
                root_conflict = not checker.add_clause(c, no_return=False)
        assert not additions[-1] and root_conflict

def check_model(model, t, same_direction):
    true = set(model)
    adj = [[int(bool(arc[i][j]) and arc[i][j] in true) for j in V] for i in V]
    for i in V:
        for j in V:
            assert adj[i][j] + adj[j][i] == int(i // 2 != j // 2)
    d = list(map(sum, adj))
    assert d[0] == 2 and d[t] == (2 if same_direction else 6)
    assert all(3 <= d[i] <= 5 for i in V if i not in (0, t))
    @lru_cache(None)
    def paths(last, remaining):
        if not remaining:
            return adj[last][0]
        return sum(paths(j, remaining ^ (1 << j)) for j in V
                   if remaining & (1 << j) and adj[last][j])
    h = paths(0, (1 << 10) - 2)
    assert h == 0
    return ["".join(map(str, row)) for row in adj], d, h

groups = [(t, same, orbit_reps(t, same)) for t in (1, 2) for same in (True, False)]
survivors = []
for t, same, reps in groups:
    tag = ("same-class" if t == 1 else "different-class") + (
        "-out-out" if same else "-out-in")
    base = ordinary_degrees(t)
    print(tag, "labeled compatible star pairs:", sum(m for _, _, m in reps),
          "orbits:", len(reps), flush=True)
    counts, proof_sizes = [], []
    for number, (a, b, multiplicity) in enumerate(reps, 1):
        fixed = stars(t, same, a, b)
        assert len(fixed) == (16 if t == 1 else 15)
        pos, neg = mask(fixed), mask(-l for l in fixed)
        blocks = [c for p, n, c in orders if not (p & neg or n & pos)]
        counts.append(len(blocks))
        cnf = [(l,) for l in sorted(fixed)] + base + blocks
        stem = f"{tag}-{number:03d}"
        with Glucose3(bootstrap_with=cnf, with_proof=True) as solver:
            sat = solver.solve()
            if sat:
                matrix, degrees, h = check_model(solver.get_model(), t, same)
                survivors.append((tag, a, b, matrix, degrees, h))
                print("LOCAL OBSTRUCTION", survivors[-1], flush=True)
                break
            proof = solver.get_proof()
        assert proof is not None
        additions = []
        for line in proof:
            words = line.split()
            if not words or words[0] == "d":
                continue
            nums = list(map(int, words))
            assert nums[-1] == 0 and all(1 <= abs(l) <= 40 for l in nums[:-1])
            additions.append(nums[:-1])
        if not additions or additions[-1]:
            additions.append([])  # This obligation must pass the same RUP check.
        with gzip.open(out / (stem + ".cnf.gz"), "wt", compresslevel=1) as f:
            f.write(f"c t={t} a={a} b={b} orbit={multiplicity}\n")
            f.write(f"p cnf 40 {len(cnf)}\n")
            f.writelines(" ".join(map(str, c)) + " 0\n" for c in cnf)
        with gzip.open(out / (stem + ".rup.gz"), "wt", compresslevel=1) as f:
            f.writelines(" ".join(map(str, c + [0])) + "\n" for c in additions)
        check_rup(cnf, additions)
        proof_sizes.append(len(additions))
    if survivors:
        break
    print(tag, "RUP-verified UNSAT:", len(proof_sizes),
          "compatible cycle clauses min/max/total:", (min(counts), max(counts), sum(counts)),
          "proof additions min/max/total:", (min(proof_sizes), max(proof_sizes), sum(proof_sizes)),
          flush=True)

if not survivors:
    for r in range(5, 9):
        den = comb(r, 2)**4
        scores = {}
        for profile in combinations_with_replacement(range(r+1), 4):
            if sum(profile) != 2*r:
                continue
            poly = [1]
            for a in profile:
                factor = [comb(a, j) * comb(r-a, 2-j) for j in range(3)]
                nxt = [0] * (len(poly) + 2)
                for i, x in enumerate(poly):
                    for j, y in enumerate(factor):
                        nxt[i+j] += x*y
                poly = nxt
            assert sum(poly) == den and sum(j*x for j, x in enumerate(poly)) == 4*den
            scores[profile] = sum(x * max(0, 3-min(j, 8-j)) for j, x in enumerate(poly))
        best = max(scores.values())
        ew = Fraction(10*best, den)
        subsets = comb(r, 2)**5
        print("r =", r, "sorted profiles =", len(scores),
              "maximizers =", [p for p, x in scores.items() if x == best],
              "max conditional vertex weight =", f"{best}/{den}",
              "E[W] upper bound =", str(ew),
              "guaranteed Hamiltonian subsets >=", max(0, ceil(subsets*(1-ew/3))),
              "out of", subsets, flush=True)
```
