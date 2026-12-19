```python
from itertools import combinations
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4, Minisat22

n = 25
V = range(n)
edges = list(combinations(V, 2))
seed = {(i, j) for i, j in edges if j - i <= 2}

def counts(red):
    fwd = ref = 0
    for i, j, k, l in combinations(V, 4):
        if (i, l) in red and (j, k) in red:
            fwd += (j, l) in red
            ref += (i, k) in red
    U = np.zeros((n, n), dtype=np.int64)
    for i, j in edges:
        U[i, j] = (i, j) not in red
    # Each entry counts increasing paths, so even the sum is <= C(25,9).
    cycles = int((U * np.linalg.matrix_power(U, 8)).sum())
    return fwd, ref, cycles

print("seed (forward, reflected, blue cycles):", counts(seed), flush=True)
assert counts(seed) == (0, 0, 1)

def lits(mask, sign):
    out = []
    while mask:
        bit = mask & -mask
        out.append(sign * bit.bit_length())
        mask ^= bit
    return out

def experiment(w):
    start = monotonic()
    B = set(range(w)) | set(range(n-w, n))
    free = [e for e in edges if e[0] in B and e[1] in B]
    bits = {e: 1 << t for t, e in enumerate(free)}
    # Positive bit = editable; -1 = fixed red; 0 = fixed blue.
    A = [[0]*n for _ in V]
    for i, j in edges:
        A[i][j] = bits.get((i, j), -int((i, j) in seed))

    neg = set()
    for i, j, k, l in combinations(V, 4):
        for bridge in (A[j][l], A[i][k]):
            triple = (A[i][l], A[j][k], bridge)
            if 0 not in triple:
                neg.add(sum(x for x in triple if x > 0))

    pos = [set() for _ in range(10)]
    def walk(first, last, remaining, mask):
        if remaining == 0:
            close = A[first][last]
            if close >= 0:
                m = mask | close
                pos[m.bit_count()].add(m)
            return
        for j in range(last+1, n-remaining+1):
            step = A[last][j]
            if step >= 0:
                walk(first, j, remaining-1, mask | step)
    for first in range(n-8):
        walk(first, first, 8, 0)

    sizes = [len(bucket) for bucket in pos]
    print("w", w, "free", len(free), "distinct red clauses", len(neg),
          "distinct blue clauses by length 0..9", sizes, flush=True)
    top = max(k for k in range(10) if sizes[k])
    with Glucose4(with_proof=True) as s:
        for m in sorted(neg):
            s.add_clause(lits(m, -1))
        # UNSAT for a prefix certifies UNSAT for the entire instance.
        # SAT is accepted only with every clause present.
        for k, bucket in enumerate(pos[:top+1]):
            if not bucket:
                continue
            for m in sorted(bucket):
                s.add_clause(lits(m, 1))
            if k < top:
                s.conf_budget(1000)
                ans = s.solve_limited()
            else:
                ans = s.solve()
            if ans is False:
                print("w", w, "UNSAT through blue length", k,
                      "elapsed", round(monotonic()-start, 2), flush=True)
                proof = s.get_proof() or []
                break
        else:
            assert ans is True
            model = set(s.get_model())
            red = (seed - set(free)) | {e for t, e in enumerate(free, 1) if t in model}
            assert all((e in red) == (e in seed) for e in edges if e not in bits)
            result = counts(red)
            print("w", w, "SAT; red mask, lex pairs LSB first:",
                  hex(sum(1 << t for t, e in enumerate(edges) if e in red)),
                  "independent counts", result, flush=True)
            assert result == (0, 0, 0)
            return

    # Check learned additions by unit propagation in a different solver.
    # Ignoring deletions is sound; an explicit final root conflict is required.
    with Minisat22() as check:
        for m in neg:
            check.add_clause(lits(m, -1))
        for bucket in pos[:k+1]:
            for m in bucket:
                check.add_clause(lits(m, 1))
        steps = 0
        for row in proof:
            if row.startswith("d"):
                continue
            clause = list(map(int, row.split()))[:-1]
            if check.propagate(assumptions=[-x for x in clause])[0]:
                print("w", w, "non-RUP proof step", steps+1, flush=True)
                return
            steps += 1
            if not check.add_clause(clause, no_return=False):
                break
        verified = not check.propagate()[0]
        print("w", w, "RUP root conflict verified:", verified,
              "checked additions:", steps, flush=True)

for w in (5, 7, 9):
    experiment(w)
```
