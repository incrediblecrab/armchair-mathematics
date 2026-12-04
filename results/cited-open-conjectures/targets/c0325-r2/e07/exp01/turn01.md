```python
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
import pickle
import time
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Glucose4

start = time.monotonic()
work = Path(mkdtemp(prefix="h4-collision-"))
print("checkpoint directory:", work, flush=True)

# Coordinates a+b*phi, with phi^2=phi+1. Use roots of squared length 4.
def canon(v):
    v = tuple(v)
    return max(v, tuple((-a, -b) for a, b in v))

zero = (0, 0)
roots = set()
for i in range(4):
    v = [zero]*4
    v[i] = (2, 0)
    roots.add(canon(v))
for signs in product((-1, 1), repeat=4):
    roots.add(canon([(s, 0) for s in signs]))
u = [zero, (1, 0), (0, 1), (-1, 1)]
for p in permutations(range(4)):
    if sum(p[i] > p[j] for i, j in combinations(range(4), 2)) % 2:
        continue
    for ss in product((-1, 1), repeat=4):
        roots.add(canon([(s*u[j][0], s*u[j][1]) for s, j in zip(ss, p)]))
h = ((2, 0), zero, zero, zero)
roots = [h] + sorted(roots - {h})
assert len(roots) == 60
ri = {v: i for i, v in enumerate(roots)}
U = (1 << 60) - 1
def elements(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mul(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c+b*d

def add(x, y):
    return x[0]+y[0], x[1]+y[1]

def sub(x, y):
    return x[0]-y[0], x[1]-y[1]

V = np.array(roots, dtype=np.int64)
A, D = V[:, :, 0], V[:, :, 1]
triples = np.array(list(combinations(range(60), 3)))
planes = set()
for batch in np.array_split(triples, 40):
    i, j, k = batch.T
    def coord(rows, col):
        return A[rows, col], D[rows, col]
    cof = []
    for omit in range(4):
        a, b, c = [l for l in range(4) if l != omit]
        def minor(p, q):
            return sub(mul(coord(j,p), coord(k,q)), mul(coord(j,q), coord(k,p)))
        t = add(sub(mul(coord(i,a), minor(b,c)), mul(coord(i,b), minor(a,c))),
                mul(coord(i,c), minor(a,b)))
        cof.append(tuple((-1)**omit * x for x in t))
    C, E = (np.stack(t, axis=1) for t in zip(*cof))
    on = ((C @ A.T + E @ D.T == 0) &
          (C @ D.T + E @ A.T + E @ D.T == 0))
    for row in np.packbits(on, axis=1, bitorder="little"):
        planes.add(int.from_bytes(row.tobytes(), "little"))
planes.discard(U)
planes = sorted(planes)
lines = set()
for i, j in combinations(range(60), 2):
    ij = (1 << i) | (1 << j)
    L = U
    for F in planes:
        if F & ij == ij:
            L &= F
    lines.add(L)
lines = sorted(lines)
assert sum(L.bit_count()*(L.bit_count()-1)//2 for L in lines) == 1770
print("ambient flat size histograms:", sorted(Counter(map(int.bit_count, lines)).items()),
      sorted(Counter(map(int.bit_count, planes)).items()), flush=True)

# Only genuine orthogonal symmetries fixing the singleton are used.
gens = []
for r in roots:
    if r != h and r[0] != zero:
        continue
    g = []
    for v in roots:
        dot = (0, 0)
        for t, s in zip(r, v):
            dot = add(dot, mul(t, s))
        w = [sub((2*t[0], 2*t[1]), mul(s, dot)) for t, s in zip(v, r)]
        assert all(not (a%2 or b%2) for a, b in w)
        g.append(ri[canon([(a//2, b//2) for a, b in w])])
    assert g[0] == 0 and len(set(g)) == 60
    gens.append(g)
pairs = {p for L in lines if L & 1 for p in combinations(elements(L ^ 1), 2)}
seeds = []
while pairs:
    seed = min(pairs)
    orbit, stack = {seed}, [seed]
    while stack:
        i, j = stack.pop()
        for g in gens:
            p = tuple(sorted((g[i], g[j])))
            if p not in orbit:
                orbit.add(p)
                stack.append(p)
    assert orbit <= pairs
    seeds.append(seed)
    pairs -= orbit
    print("singleton collision pair orbit:", seed, len(orbit), flush=True)

# 0 is the fixed singleton. Private colors are 0,1,2; absence is allowed.
nvar = 0
cnf = []
def fresh():
    global nvar
    nvar += 1
    return nvar
def clause(*xs):
    cnf.append(list(xs))
def disj(xs):
    w = fresh()
    clause(-w, *xs)
    for x in xs:
        clause(-x, w)
    return w
def multiple(xs):
    w = fresh()
    for x, y in combinations(xs, 2):
        clause(-x, -y, w)
    for i in range(len(xs)):
        clause(-w, *xs[:i], *xs[i+1:])
    return w

x = {i: [fresh() for _ in range(3)] for i in range(1,60)}
selected = []
for i in x:
    for a, b in combinations(x[i], 2):
        clause(-a, -b)
    selected.append(disj(x[i]))
for c in range(3):
    clause(*(x[i][c] for i in x))
# The singleton witness pair names color 0. Order the two remaining colors.
for i in x:
    clause(-x[i][2], *(x[j][1] for j in range(1,i)))

witness = {(i,c): [] for i in x for c in range(3)}
for L in lines:
    pts = list(elements(L & ~1))
    by = [[x[i][c] for i in pts] for c in range(3)]
    if L & 1:
        for i, j in combinations(pts, 2):
            for c, d in permutations(range(3), 2):
                clause(-x[i][c], -x[j][d])
    elif len(pts) == 2:
        for arr in by:
            clause(-arr[0], -arr[1])
    else:
        pos, mult = list(map(disj, by)), list(map(multiple, by))
        clause(*(-a for a in pos))
        for c in range(3):
            clause(-mult[c], *(pos[d] for d in range(3) if d != c))
        for a, b in combinations(mult, 2):
            clause(-a, -b)
        for i in pts:
            for c in range(3):
                witness[i,c].extend(mult[d] for d in range(3) if d != c)
for (i,c), ws in witness.items():
    clause(-x[i][c], *ws)

for F in planes:
    pts = list(elements(F & ~1))
    by = [[x[i][c] for i in pts] for c in range(3)]
    if F & 1:
        clause(*(-disj(arr) for arr in by))
    else:
        single = []
        for arr in by:
            w = fresh()
            single.append(w)
            clause(-w, *arr)
            for a, b in combinations(arr, 2):
                clause(-w, -a, -b)
        for i in pts:
            clause(-selected[i-1], *single)

with ITotalizer(lits=selected, ubound=17, top_id=nvar) as cardinality:
    cnf.extend(cardinality.cnf.clauses)
    rhs = list(cardinality.rhs)
data = dict(roots=roots, lines=lines, planes=planes, seeds=seeds, x=x,
            selected=selected, rhs=rhs, cnf=cnf)
with (work/"search.pkl").open("wb") as f:
    pickle.dump(data, f)
print("SAT variables/clauses:", max(abs(v) for cl in cnf for v in cl), len(cnf),
      "setup seconds:", round(time.monotonic()-start, 2), flush=True)

solver = Glucose4(bootstrap_with=cnf)
timer = Timer(max(1, 265-(time.monotonic()-start)), solver.interrupt)
timer.daemon = True
timer.start()
try:
    done = False
    for size in range(4, 19):
        for s, (i,j) in enumerate(seeds):
            assumptions = [x[i][0], x[j][0], -rhs[size-1]]
            ans = solver.solve_limited(assumptions=assumptions, expect_interrupt=True)
            if ans is None:
                print("TIME LIMIT: first unfinished (size,seed-index)", size, s, flush=True)
                done = True
                break
            if ans:
                model = {l for l in solver.get_model() if l > 0}
                blocks = [[0]] + [[k for k in x if x[k][c] in model] for c in range(3)]
                masks = [sum(1 << k for k in block) for block in blocks]
                for rank, flats in [(2,lines),(3,planes),(4,[U])]:
                    for F in flats:
                        counts = [(F&m).bit_count() for m in masks]
                        assert not any(counts) or (1 in counts and sum(v>0 for v in counts)<=rank)
                assert all(any((L>>k)&1 and any((L&m).bit_count()>=2 for m in masks if m!=own)
                               for L in lines) for own in masks for k in elements(own))
                print("FIRST CANDIDATE (not a counterexample):", blocks, flush=True)
                print("indexed normals (a,b denotes a+b*phi):",
                      [(k,roots[k]) for block in blocks for k in block], flush=True)
                with (work/"candidate.pkl").open("wb") as f:
                    pickle.dump(blocks, f)
                done = True
                break
        if done:
            break
        print("EXHAUSTED sizes through", size, "candidate count 0; seconds",
              round(time.monotonic()-start, 2), flush=True)
finally:
    timer.cancel()
    solver.delete()
```
