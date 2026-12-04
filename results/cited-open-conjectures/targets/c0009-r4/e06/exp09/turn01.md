```python
from itertools import combinations, product
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

start = monotonic()
n = 40
edges = list(combinations(range(n), 2))
eid = {e: k for k, e in enumerate(edges, 1)}
s = Minisat22()
add = s.add_clause
nv = len(edges)

def fresh():
    global nv
    nv += 1
    return nv

def possible(i, j):
    return i // 8 != j // 8 or j == i + 1

slots = []
for t, capacity in enumerate((2, 1, 1, 1, 2)):
    a = 8*t
    row = [eid[a+i, a+i+1] for i in range(7)]
    slots.extend(row)
    for i, j in combinations(range(a, a+8), 2):
        if j != i+1:
            add([-eid[i, j]])
    for sub in combinations(row, capacity+1):
        add([-x for x in sub])
    for x, y in zip(row, row[1:]):
        add([-x, -y])

# Q[i,j] is forced by every strictly increasing blue two-edge path.
Q = {}
for i, j in edges:
    mids = [h for h in range(i+1, j) if possible(i,h) and possible(h,j)]
    if mids:
        q = Q[i,j] = fresh()
        for h in mids:
            add([-eid[i,h], -eid[h,j], q])
for i, j in edges:
    if possible(i,j):
        for h in range(i+2, j-1):
            if (i,h) in Q and (h,j) in Q:
                add([-Q[i,h], -Q[h,j], -eid[i,j]])

# An alternating red k-path in [i,j] starting at i (d=0) or j (d=1).
# The first step either uses the opposite extreme or skips it.
prev = {}
for k in range(2, 11):
    cur = {}
    for i, j in edges:
        if j-i+1 < k:
            continue
        for d in (0, 1):
            tail = (1, i+1, j) if d == 0 else (0, i, j-1)
            clause = [eid[i,j]] if k == 2 else [eid[i,j], -prev[tail]]
            if k < 10:
                z = cur[d,i,j] = fresh()
                clause.append(z)
                if k > 2:
                    add([-z, prev[d,i,j]])
            add(clause)
    if k < 10:
        for (d,i,j), z in cur.items():
            smaller = (d,i,j-1) if d == 0 else (d,i+1,j)
            if smaller in cur:
                add([-cur[smaller], z])
    prev = cur

two = [p for p in combinations(range(7), 2) if p[1]-p[0] > 1]
one = [(i,) for i in range(7)]
layouts = []
for parts in product(two, one, one, one, two):
    layouts.append(sum(1 << (7*t+i) for t,p in enumerate(parts) for i in p))
M = np.array(layouts, dtype=np.uint64)
excluded = np.zeros(len(M), dtype=bool)
lookup = {v: i for i,v in enumerate(slots)}

def reflect(m):
    return sum(1 << (34-i) for i in range(35) if m >> i & 1)

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def canonical_and_recount(model, m):
    pos = set(v for v in model if v > 0)
    U = np.zeros((n,n), dtype=np.int64)
    for (i,j), v in eid.items():
        if v in pos:
            U[i,j] = 1
    assert {v for v in slots if v in pos} == {slots[i] for i in indices(m)}
    U[:8,32:] = 0
    four = np.linalg.matrix_power(U, 4)
    assert not np.any(four * U)
    U[:8,32:] = (four[:8,32:] == 0)

    # Count by fixed first TWO extremes, independently of the SAT interval flags.
    @lru_cache(None)
    def count(k, i, j, d):
        if U[i,j] or j-i+1 < k:
            return 0
        if k == 2:
            return 1
        if d == 0:
            return sum(count(k-1,h,j,1) for h in range(i+1,j))
        return sum(count(k-1,i,h,0) for h in range(i+1,j))
    I, R = (sum(count(10,i,j,d) for i,j in edges) for d in (0,1))
    C = sum(1 for a,b,c,d,e in combinations(range(n),5)
            if U[a,b] and U[b,c] and U[c,d] and U[d,e] and U[a,e])
    assert C == int((np.linalg.matrix_power(U,4)*U).sum())
    assert (I,R,C) == (0,0,0), (I,R,C)
    print("verified layout", list(indices(m)), "certificate", (I,R,C),
          "bits", ''.join(str(U[i,j]) for i,j in edges), flush=True)

# Free first-to-last bits in the SAT instance are equivalent for existence:
# on any SAT model, erase them, then simultaneously apply the specified U^4 rule.
rng = np.random.default_rng(4705)
order = rng.permutation(len(M))
preferred = [sum(1 << i for i in p) for p in
             [(0,6,7,14,21,28,34), (0,2,7,14,21,32,34),
              (0,6,10,17,24,28,34), (1,5,8,19,22,29,33)]]
first = [layouts.index(m) for m in preferred]
s.set_phases(list(range(1,781)))
print("layouts", len(M), "vars", nv, "clauses", s.nof_clauses(), flush=True)
attempts = unknown = feasible = 0
skipped_refl = set()
core_hist = {}
last = start
for idx in first + order.tolist():
    if monotonic()-start > 265:
        break
    m = layouts[idx]
    if excluded[idx] or m in skipped_refl:
        continue
    skipped_refl.update((m,reflect(m)))
    ass = [slots[i] for i in indices(m)]
    s.conf_budget(6000)
    ans = s.solve_limited(assumptions=ass)
    attempts += 1
    if ans is True:
        canonical_and_recount(s.get_model(), m)
        feasible += 1 + (m != reflect(m))
        break
    if ans is False:
        core = s.get_core() or []
        c = sum(1 << lookup[v] for v in core)
        assert c & m == c
        for h in {c, reflect(c)}:
            h = np.uint64(h)
            excluded |= (M & h) == h
        core_hist[len(core)] = core_hist.get(len(core),0)+1
    else:
        unknown += 1
    if attempts <= 4 or monotonic()-last > 30:
        print("attempts", attempts, "last slots", list(indices(m)), "SAT?", ans,
              "budget-outs", unknown, "layouts excluded", int(excluded.sum()),
              "core sizes", core_hist, flush=True)
        last = monotonic()
print("full-completion counts: certified feasible", feasible, "proven impossible",
      int(excluded.sum()), "unresolved", len(M)-int(excluded.sum())-feasible,
      "solver calls", attempts, "budget-outs", unknown, "core sizes", core_hist,
      "seconds", round(monotonic()-start,1), flush=True)
s.delete()
```
