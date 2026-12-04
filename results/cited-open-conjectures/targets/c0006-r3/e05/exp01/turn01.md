```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
import json
from pysat.formula import CNF
from pysat.solvers import Solver

work = Path(mkdtemp(prefix="mc7-ap5-"))
print("workspace", work, flush=True)
N = 26
V = range(N)
pairs = list(combinations(V, 2))
F = CNF()
nv = 0

def new():
    global nv
    nv += 1
    return nv

X = [[0] * N for _ in V]
for i, j in pairs:
    X[i][j] = X[j][i] = new()  # positive = blue

false = new()
F.append([-false])

def either(xs):
    if not xs:
        return false
    if len(xs) == 1:
        return xs[0]
    z = new()
    for x in xs:
        F.append([-x, z])
    F.append([-z, *xs])
    return z

def both(*xs):
    return -either([-x for x in xs])

# Exact unary totalizer, truncated only above cap. Output index k-1 means >= k.
def count(xs, cap):
    if len(xs) <= 1:
        return list(xs)
    mid = len(xs) // 2
    a, b = count(xs[:mid], cap), count(xs[mid:], cap)
    o = [new() for _ in range(min(len(xs), cap))]
    for i in range(len(a) + 1):
        for j in range(min(len(b), len(o) - i) + 1):
            s = i + j
            if s:
                F.append(([-a[i-1]] if i else []) +
                         ([-b[j-1]] if j else []) + [o[s-1]])
            if s < len(o):
                F.append(([a[i]] if i < len(a) else []) +
                         ([b[j]] if j < len(b) else []) + [-o[s]])
    return o

def exact(out, k):
    return ([out[k-1]] if k else []) + ([-out[k]] if k < len(out) else [])

def recount(n, blue):
    # Independent ordered-subset traversal; chords are not tested.
    def isblue(a, b):
        return (min(a, b), max(a, b)) in blue
    mc = ap = n7 = n5 = 0
    for s in combinations(range(n), 7):
        n7 += 1
        mc += all(not isblue(s[i-1], s[i]) for i in range(7))
    for a, b, c, d, e in combinations(range(n), 5):
        n5 += 1
        ap += all(isblue(u, v) for u, v in ((a,e), (e,b), (b,d), (d,c)))
    return len(blue), (mc, n7), (ap, n5)

hint25 = {(i,j) for i,j in combinations(range(25), 2) if j-i <= 3}
hint25.update((i-1,j-1) for i,j in [(1,5),(1,24),(2,24),(2,25)])
hint25.difference_update((i-1,j-1) for i,j in [(2,4),(2,5),(21,24),(22,24)])
print("lower witness: blue edges, (MC7, tested), (AP5, tested):",
      recount(25, hint25), flush=True)
hint = [X[i][j] if ((i,j) in hint25 or (j == 25 and j-i <= 3))
        else -X[i][j] for i,j in pairs]

for a,b,c,d,e in combinations(V, 5):
    F.append([-X[a][e], -X[b][e], -X[b][d], -X[c][d]])

# Exact compact MC7 encoding, in addition to the expanded clauses used below.
# P[i,d,h] is forced by every clockwise red h-edge path from i to i+d.
P = {}
for d in range(1, N):
    for i in V:
        j = (i+d) % N
        P[i,d,1] = -X[i][j]
        for h in range(2, min(4,d)+1):
            z = P[i,d,h] = new()
            for a in range(1,h):
                for t in range(a, d-(h-a)+1):
                    F.append([-P[i,t,a], -P[(i+t)%N,d-t,h-a], z])
for i in V:
    for d in range(3,N-3):
        F.append([-P[i,d,3], -P[(i+d)%N,N-d,4]])

deg = []
for v in V:
    dv = count([X[v][w] for w in V if w != v], 20)
    deg.append(dv)
    F.append([dv[4]])
    F.append([-dv[19]])  # degree >=20 alone would exceed total excess 14
high = count([dv[5] for dv in deg], 15)
excess = count([q for dv in deg for q in dv[5:19]], 15)

# Cyclic ranks of the red neighbours of each root v. T[h-1] means rank >= h.
# For a tight root, each of the five exact-rank classes must contain four vertices.
for v in V:
    order = [(v+d)%N for d in range(1,N)]
    T = {}
    groups = [[] for _ in range(5)]
    for w in order:
        t = T[w] = [-X[v][w]] + [new() for _ in range(4)]
        for h in range(4):
            F.append([-t[h+1], t[h]])
            groups[h].append(both(t[h], -t[h+1]))
        groups[4].append(t[4])
    for u,w in combinations(order, 2):
        cond = [X[u][w], X[v][w]]
        for h in range(4):
            F.append(cond + [-T[u][h], T[w][h+1]])
        F.append(cond + [-T[u][4]])
    for g in groups:
        size = count(g, 5)
        F.append([-size[4]])
        F.append([deg[v][5], size[3]])

# In column j list its blue left neighbours in increasing order. An edge
# strictly between the first and last is "middle". Row b has at most one
# middle edge: two at d<e give a,e,b,d,c for some a<b<c<d<e.
# Count edges exactly as first + distinct last + middle, so the 72 possible
# slots give an exact edge-total split using only 0..7 vacancies.
slots = []
middle = [[] for _ in V]
for j in range(1, N):
    col = [X[i][j] for i in range(j)]
    slots.extend(count(col, 2))
    for i in range(1,j-1):
        middle[i].append(both(col[i], either(col[:i]), either(col[i+1:])))
for row in middle:
    if row:
        r = count(row, 2)
        slots.append(r[0])
        if len(r) == 2:
            F.append([-r[1]])
assert len(slots) == 72
missing = count([-s for s in slots], 8)
branches = {}
for m in range(65,73):
    e = 2*m-130
    units = exact(missing,72-m) + exact(excess,e) + [-high[e]]
    if m == 65:
        units += [-dv[5] for dv in deg]
    if m == 72:
        units += slots
    branches[m] = units

F.to_file(str(work/"compact.cnf"))
(work/"branches.json").write_text(json.dumps(branches))
(work/"phases.json").write_text(json.dumps(hint))
print("compact variables, clauses:", nv, len(F.clauses), flush=True)

with Solver(name="g4", bootstrap_with=F.clauses) as S:
    nmc = 0
    for a,b,c,d,e,f,g in combinations(V, 7):
        S.add_clause([X[a][b], X[b][c], X[c][d], X[d][e],
                      X[e][f], X[f][g], X[a][g]])
        nmc += 1
    print("added expanded MC7 clauses:", nmc, flush=True)
    for m in (65,72,66,71,67,70,68,69):
        S.set_phases(hint)
        old = S.accum_stats()["conflicts"]
        start = monotonic()
        timer = Timer(19, S.interrupt)
        timer.start()
        try:
            ans = S.solve_limited(assumptions=branches[m], expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            S.clear_interrupt()
        print("m", m, {True:"SAT", False:"UNSAT (unchecked)", None:"UNKNOWN"}[ans],
              "conflicts", S.accum_stats()["conflicts"]-old,
              "seconds", round(monotonic()-start,2), flush=True)
        if ans is True:
            pos = {q for q in S.get_model() if q > 0}
            blue = {(i,j) for i,j in pairs if X[i][j] in pos}
            cert = recount(26, blue)
            assert cert == (m, (0,657800), (0,65780)), cert
            print("BLUE 1-based:", sorted((i+1,j+1) for i,j in blue))
            print("certificate:", cert, flush=True)
            break
```
