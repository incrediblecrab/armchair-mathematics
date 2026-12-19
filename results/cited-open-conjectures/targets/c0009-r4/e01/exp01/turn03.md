```python
from itertools import combinations, product
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Solver, NoSuchSolverError

for engine in ("cadical195", "cadical153", "g4"):
    try:
        with Solver(name=engine):
            break
    except NoSuchSolverError:
        continue
print("solver:", engine, flush=True)

@lru_cache(None)
def images(n, a):
    S = np.array(list(combinations(range(n), a)), dtype=np.int16)
    p = [i//2 if i%2 == 0 else a-1-i//2 for i in range(a)]
    return tuple(n*T[:, p[:-1]] + T[:, p[1:]] for T in (S, S[:, ::-1]))

def longest(blue):
    n = len(blue)
    col = [1]*n
    best = 1
    for i in reversed(range(n)):
        row = 1
        for j in range(i+1, n):
            if not blue[i, j]:
                f, g = 1+col[j], 1+row
                row, col[j] = max(row, f), max(col[j], g)
        best = max(best, row)
    return max(best, *col)

def blocks(sizes):
    ends = np.cumsum((0,)+sizes).tolist()
    return [range(l, r) for l, r in zip(ends, ends[1:])]

def maskrows(M):
    return [sum(int(v) << j for j, v in enumerate(row)) for row in M]

def check_candidate(sizes, a, table, model):
    b, n = len(sizes), sum(sizes)
    B = blocks(sizes)
    val = np.zeros(int(table.max())+1, dtype=bool)
    for lit in model:
        if lit > 0:
            val[lit] = True
    blue = (table == -1) | val[np.maximum(table, 0)]
    mats = [blue[np.ix_(B[i], B[i+1])] for i in range(b-1)]
    reach = mats[0]
    for mat in mats[1:]:
        reach = reach @ mat
    assert not (reach & blue[np.ix_(B[0], B[-1])]).any()
    blue[np.ix_(B[0], B[-1])] = ~reach
    blue[np.ix_(B[-1], B[0])] = (~reach).T
    L = longest(blue)
    if L >= a:
        return False
    red = [int(np.count_nonzero(~blue.ravel()[I].any(axis=1))) for I in images(n, a)]
    cycles = sum(all(blue[T[i-1], T[i]] for i in range(b))
                 for T in combinations(range(n), b))
    assert red == [0, 0] and cycles == 0
    print("CERTIFICATE: a,b,N,sizes,L:", a,b,n,sizes,L,
          "\nadjacent blue row masks, bit j = j-th vertex of next clique:",
          [maskrows(M) for M in mats], "\nclosing blue row masks:", maskrows(~reach),
          "\nother nonadjacent pairs blue; red counts identity/reflection, blue cycles:",
          red, cycles, flush=True)
    return True

def test(sizes, a):
    n, b = sum(sizes), len(sizes)
    B = blocks(sizes)
    # 0 = fixed red, -1 = fixed blue, positive = independently variable blue.
    table = np.zeros((n, n), dtype=np.int16)
    nv = 0
    for i, j in combinations(range(b), 2):
        for u, v in product(B[i], B[j]):
            if j == i+1 or (i == 0 and j == b-1):
                nv += 1
                table[u, v] = table[v, u] = nv
            else:
                table[u, v] = table[v, u] = -1
    with Solver(name=engine) as sol:
        for T in product(*B):
            sol.add_clause([-int(table[T[i-1], T[i]]) for i in range(b)])
        R = np.concatenate([table.ravel()[I] for I in images(n, a)])
        R = R[(R >= 0).all(axis=1)]
        length = (R != 0).sum(axis=1)
        low = -1
        for high, budget in ((2, 2000), (4, 8000), (a-1, 60000)):
            U = np.sort(R[(length > low) & (length <= high)], axis=1)
            if len(U):
                for row in np.unique(U, axis=0).tolist():
                    sol.add_clause([x for x in row if x])
            sol.conf_budget(budget)
            status = sol.solve_limited()
            if status is False:
                return "UNSAT through clause length "+str(high)
            if status is True and check_candidate(sizes, a, table, sol.get_model()):
                return "HIT"
            low = high
        if status is True:
            raise AssertionError("full SAT model failed independent certificate")
        return "UNKNOWN"

start = monotonic()
for a, b, n in ((7, 4, 21), (9, 3, 20)):
    cases = [s for s in product(range(1, a), repeat=b)
             if sum(s) == n and s <= s[::-1]]
    cases.sort(key=lambda s: (max(s)-min(s), s))
    verdicts = []
    for s in cases:
        verdict = test(s, a)
        verdicts.append(verdict)
        print((a, b, n), s, verdict, "elapsed", round(monotonic()-start, 1), flush=True)
        if verdict == "HIT":
            break
    print("partition orbits:", len(cases), "tested:", len(verdicts),
          "UNSAT:", sum(v.startswith("UNSAT") for v in verdicts),
          "UNKNOWN:", verdicts.count("UNKNOWN"), flush=True)
    if "HIT" in verdicts:
        break
```
