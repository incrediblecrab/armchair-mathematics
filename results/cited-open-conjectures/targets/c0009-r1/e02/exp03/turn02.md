```python
from itertools import combinations, product, batched
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
n, m, target = 22, 11, 10
pairs = list(combinations(range(m), 2))
cnf = []
P, X, E = {}, {}, {}
for h, (i, j) in enumerate(pairs):
    p, x, e = 3*h+1, 3*h+2, 3*h+3
    for table, v in ((P,p), (X,x), (E,e)):
        table[i,j] = table[j,i] = v
    cnf.extend(([p,x,e], [-p,-x], [-p,-e], [-x,-e]))

# A triangle lifts precisely when the number of crossed relations is even.
for i,j,k in combinations(range(m), 3):
    for a,b,c in product(range(2), repeat=3):
        if (a+b+c) % 2 == 0:
            cnf.append([-(P,X)[a][i,j], -(P,X)[b][j,k], -(P,X)[c][i,k]])

# The blue neighbors of any vertex form a red clique. Together with its
# mirror neighbor, nine occupied relations would already give a red K10.
for i in range(m):
    for others in combinations([j for j in range(m) if j != i], 9):
        cnf.append([E[i,j] for j in others])

# B[u][v] is a positive blue literal, or 0 for a fixed blue mirror edge.
B = [[0]*n for _ in range(n)]
for u,v in combinations(range(n), 2):
    i,j = min(u,21-u), min(v,21-v)
    if i != j:
        B[u][v] = B[v][u] = (P if (u<m) == (v<m) else X)[i,j]

# Q(i,j,k): a direct k-path starts at i inside [i,j].
# It either skips j, or uses red ij and then a reflected (k-1)-path
# starting at j inside [i+1,j]. Host reflection makes that tail direct
# inside [21-j,20-i]. Forbid k=10 everywhere; k=1 is always true.
Q = {}
nv = 3*len(pairs)
for d in range(1,n):
    for i in range(n-d):
        j = i+d
        for k in range(2,min(target,d+1)+1):
            head = []
            if k < target:
                nv += 1
                Q[i,j,k] = nv
                head = [nv]
                if k <= d:
                    cnf.append([-Q[i,j-1,k], nv])
                if k > 2:
                    cnf.append([-nv, Q[i,j,k-1]])
            if B[i][j]:
                tail = [] if k == 2 else [-Q[21-j,20-i,k-1]]
                cnf.append([B[i][j]] + tail + head)

# Supplement the exact recurrence with direct clauses from the paper.
# Keep short clauses, small spans, and all mirror-pair transversals.
zig = (0,9,1,8,2,7,3,6,4,5)
edges = tuple(zip(zig,zig[1:]))
extra = set()
for s in combinations(range(n),target):
    clause = {B[s[a]][s[b]] for a,b in edges}
    if 0 not in clause and (len(clause) <= 6 or s[-1]-s[0] <= 12 or
                            len({min(u,21-u) for u in s}) == target):
        extra.add(tuple(sorted(clause)))
cnf.extend(sorted(extra, key=lambda c: (len(c),c)))
print("unrestricted mirror-pair CNF:", nv, "variables,", len(cnf),
      "clauses including", len(extra), "direct subset clauses", flush=True)

with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
    timer = Timer(180, solver.interrupt)
    timer.start()
    try:
        result = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("SAT result:", result, "stats:", solver.accum_stats(),
          "elapsed:", round(monotonic()-start,2), flush=True)
    model = set(solver.get_model()) if result is True else None
    proof = solver.get_proof() if result is False else None

if result is False:
    # Independently replay the proof by reverse unit propagation.
    # Ignoring deletion lines is sound: retained proved clauses only
    # strengthen unit propagation.
    checked = 0
    with Minisat22(bootstrap_with=cnf) as verifier:
        for line in proof:
            words = line.split()
            if not words or words[0] == "d":
                continue
            assert words[-1] == "0"
            clause = list(map(int, words[:-1]))
            ok, _ = verifier.propagate(assumptions=[-v for v in clause])
            assert not ok, ("non-RUP proof line", checked, clause)
            verifier.add_clause(clause)
            checked += 1
        assert not verifier.propagate()[0], "no verified root contradiction"
    print("UNSAT verified by RUP;", checked, "clause additions", flush=True)

elif result is True:
    rows = ["".join("-" if i == j else "P" if P[i,j] in model else
                    "X" if X[i,j] in model else "." for j in range(m))
            for i in range(m)]
    print("rows in left-half position order:\n" + "\n".join(rows), flush=True)
    import numpy as np
    blue = np.zeros((n,n), dtype=bool)
    for u,v in combinations(range(n),2):
        i,j = min(u,21-u), min(v,21-v)
        blue[u,v] = blue[v,u] = (
            i == j or rows[i][j] == ("P" if (u<m) == (v<m) else "X"))
    triangles = sum(bool(blue[i,j] and blue[j,k] and blue[i,k])
                    for i,j,k in combinations(range(n),3))
    def counts(k):
        z = [h//2 if h%2 == 0 else k-1-h//2 for h in range(k)]
        out = [0,0]
        for batch in batched(combinations(range(n),k),8192):
            s = np.asarray(batch)
            for o,path in enumerate((z,[k-1-u for u in z])):
                out[o] += int((~blue[s[:,path[:-1]],s[:,path[1:]]].any(axis=1)).sum())
        return out
    ten = counts(10)
    print("independent counts: blue triangles", triangles,
          "red ten-subsets (direct, reflected)", ten, flush=True)
    assert triangles == 0 and ten == [0,0]
    for k in range(9,1,-1):
        ck = counts(k)
        if any(ck):
            print("exact red maximum", k, "with counts", ck)
            break
else:
    print("Time limit; unrestricted mirror-pair family not decided.")
```
