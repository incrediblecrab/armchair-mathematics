```python
from itertools import combinations, product
from hashlib import sha256
from math import comb
import numpy as np
from pysat.solvers import Glucose3, Minisat22

n = 27
sizes = (6, 5, 5, 5, 6)
block = [i for i, size in enumerate(sizes) for _ in range(size)]
parts = [[v for v in range(n) if block[v] == i] for i in range(5)]
E = np.zeros((n, n), dtype=np.int16)
nv = 0
for u, v in combinations(range(n), 2):
    dist = (block[v] - block[u]) % 5
    if dist in (1, 4):
        nv += 1
        E[u, v] = E[v, u] = nv  # positive literal means red
    elif dist:
        E[u, v] = E[v, u] = -1  # fixed red; 0 means fixed blue
red = [tuple(-int(E[t[i-1], t[i]]) for i in range(5))
       for t in product(*parts)]
assert nv == 146 and len(set(red)) == 4500

T = np.fromiter(combinations(range(n), 7), dtype=(np.uint8, (7,)),
                count=comb(n, 7)).T.copy()
steps = (0, 6, 1, 5, 2, 4, 3)
digest = sha256()

def blue_clauses(L):
    edges = np.stack([L[T[i], T[j]] for i, j in zip(steps, steps[1:])], axis=1)
    viable = edges[(edges >= 0).all(axis=1)]
    raw = {tuple(sorted(x for x in row if x)) for row in viable.tolist()}
    minimal = set()
    for c in sorted(raw, key=lambda x: (len(x), x)):
        if not any(sub in minimal for k in range(len(c)) for sub in combinations(c, k)):
            minimal.add(c)
    return len(viable), sorted(minimal, key=lambda x: (len(x), x))

def check_proof(formula, proof, cut):
    adds = 0
    digest.update(f"cut {cut}\n".encode())
    with Minisat22(bootstrap_with=formula) as checker:
        for line in [*proof, "0"]:
            if line.startswith("d"):
                continue
            fields = list(map(int, line.split()))
            assert fields[-1] == 0
            c = fields[:-1]
            consistent, _ = checker.propagate(assumptions=[-x for x in c])
            assert not consistent, (cut, adds, c, "not reverse-unit-propagating")
            digest.update((" ".join(map(str, fields)) + "\n").encode())
            adds += 1
            if not c:
                return adds
            checker.add_clause(c)

def verify_model(L, model):
    positive = set(x for x in model if x > 0)
    bits = ''.join('1' if L[i,j] == -1 or int(L[i,j]) in positive else '0'
                   for i, j in combinations(range(n), 2))
    print("ORDERED_BITS lexicographic i<j, 1=red:", bits, flush=True)
    R = [[0]*n for _ in range(n)]
    for (i,j), x in zip(combinations(range(n), 2), bits, strict=True):
        R[i][j] = R[j][i] = int(x)
    mc = sum(R[a][b] and R[b][c] and R[c][d] and R[d][e] and R[e][a]
             for a,b,c,d,e in combinations(range(n), 5))
    ap = sum(not (R[a][g] or R[g][b] or R[b][f] or R[f][c] or R[c][e] or R[e][d])
             for a,b,c,d,e,f,g in combinations(range(n), 7))
    print("EXACT_COUNTS", mc, "/", comb(n,5), ap, "/", comb(n,7), flush=True)
    assert mc == ap == 0

excluded, unknown = [], []
for cut in range(n):
    order = (np.arange(n) + cut) % n
    L = E[np.ix_(order, order)]
    viable, blue = blue_clauses(L)
    widths = sorted({len(c) for c in blue})
    result = None
    for w in widths:
        formula = red + [c for c in blue if len(c) <= w]
        with Glucose3(bootstrap_with=formula, with_proof=True) as solver:
            solver.conf_budget(60000 if w == widths[-1] else 2000)
            result = solver.solve_limited()
            if result is False:
                adds = check_proof(formula, solver.get_proof(), cut)
                excluded.append(cut)
                print("UNSAT cut=%d viable=%d minimal=%d sufficient_width=%d "
                      "used_blue=%d checked_RUP_additions=%d" %
                      (cut, viable, len(blue), w, len(formula)-len(red), adds), flush=True)
                break
            if result is True and w == widths[-1]:
                print("SAT cut", cut, flush=True)
                verify_model(L, solver.get_model())
                break
    if result is True:
        break
    if result is None:
        unknown.append(cut)
        print("BUDGET_LIMIT cut", cut, flush=True)
print("checked_UNSAT", excluded, "unresolved", unknown,
      "checked_proof_prefixes_sha256", digest.hexdigest(), flush=True)
```
