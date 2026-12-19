```python
from itertools import combinations, product, batched
from threading import Timer
from pysat.solvers import Glucose4, Minisat22
import numpy as np

# Same family on K22. The previous UNSAT result gives minimum >= 10;
# coloring just the edges between the two halves blue gives minimum <= 11.
# Decide the remaining gap by asking whether order 11 can be avoided.
n, m, k = 22, 11, 11
pairs = list(combinations(range(m), 2))
rel = {}
cnf = []
for h, (i, j) in enumerate(pairs):
    p, x, e = 3*h+1, 3*h+2, 3*h+3
    rel[i,j] = rel[j,i] = (p,x,e)
    cnf.extend(([p,x,e], [-p,-x], [-p,-e], [-x,-e]))
for i,j,h in combinations(range(m),3):
    for a,b in product(range(2),repeat=2):
        cnf.append([-rel[i,j][a], -rel[j,h][b], -rel[i,h][a^b]])
for i in range(m):
    # Otherwise vertex i has 11 blue neighbors, forming a red K11.
    cnf.append([rel[i,j][2] for j in range(m) if i != j])

B = [[0]*n for _ in range(n)]
for u,v in combinations(range(n),2):
    i,j = min(u,21-u), min(v,21-v)
    if i != j:
        B[u][v] = B[v][u] = rel[i,j][int((u<m) != (v<m))]

q = {}
nv = 3*len(pairs)
for d in range(1,n):
    for i in range(n-d):
        j = i+d
        for h in range(2,min(k,d+1)+1):
            head = []
            if h < k:
                nv += 1
                q[i,j,h] = nv
                head = [nv]
                if h <= d:
                    cnf.append([-q[i,j-1,h],nv])
                if h > 2:
                    cnf.append([-nv,q[i,j,h-1]])
            if B[i][j]:
                tail = [] if h == 2 else [-q[21-j,20-i,h-1]]
                cnf.append([B[i][j]] + tail + head)

def zig(h):
    return [a//2 if a%2 == 0 else h-1-a//2 for a in range(h)]

edges = list(zip(zig(k),zig(k)[1:]))
extra = set()
for s in combinations(range(n),k):
    c = {B[s[a]][s[b]] for a,b in edges}
    if 0 not in c and (len(c) <= 7 or s[-1]-s[0] <= 13 or
                       len({min(u,21-u) for u in s}) == k):
        extra.add(tuple(sorted(c)))
cnf.extend(sorted(extra, key=lambda c:(len(c),c)))
print("K22 mirror family, avoid order 11:", nv, "variables,", len(cnf),
      "clauses", flush=True)

with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
    timer = Timer(140, solver.interrupt)
    timer.start()
    try:
        result = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("SAT result:", result, "conflicts:", solver.accum_stats()["conflicts"],
          flush=True)
    model = set(solver.get_model()) if result is True else None
    proof = solver.get_proof() if result is False else None

if result is False:
    checked = 0
    with Minisat22(bootstrap_with=cnf) as verifier:
        for line in proof:
            w = line.split()
            if not w or w[0] == "d":
                continue
            assert w[-1] == "0"
            c = list(map(int,w[:-1]))
            assert not verifier.propagate(assumptions=[-v for v in c])[0]
            verifier.add_clause(c)
            checked += 1
        assert not verifier.propagate()[0]
    print("Order-11 exclusion verified by RUP:", checked, "additions", flush=True)

rows = ["".join("-" if i == j else "X" if model is None else
                next(ch for ch,v in zip("PX.",rel[i,j]) if v in model)
                for j in range(m)) for i in range(m)]
print("SAT witness" if model is not None else "All-crossed upper-bound witness")
print("\n".join(rows))
blue = np.zeros((n,n),dtype=bool)
for u,v in combinations(range(n),2):
    i,j = min(u,21-u),min(v,21-v)
    blue[u,v] = blue[v,u] = (
        i == j or rows[i][j] == ("P" if (u<m) == (v<m) else "X"))
tri = sum(bool(blue[u,v] and blue[u,w] and blue[v,w])
          for u,v,w in combinations(range(n),3))
print("Explicit blue triangles:", tri)
assert tri == 0
for h in (10,11,12):
    path = zig(h)
    counts = [0,0]
    for batch in batched(combinations(range(n),h),8192):
        s = np.asarray(batch)
        for o,p in enumerate((path,[h-1-v for v in path])):
            counts[o] += int((~blue[s[:,p[:-1]],s[:,p[1:]]].any(axis=1)).sum())
    print("order", h, "direct/reflected:", counts, flush=True)
    assert counts[0] == counts[1]
    assert (counts[0] > 0) == (h <= (10 if model is not None else 11))
print("Unrestricted mirror-family minimum:",
      10 if result is True else 11 if result is False else "10 or 11")
```
