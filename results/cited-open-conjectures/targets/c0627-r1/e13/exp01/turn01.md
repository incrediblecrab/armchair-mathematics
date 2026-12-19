```python
import itertools as it
import math
import time
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = time.monotonic()
rng = np.random.default_rng(814896)
bits = np.array([[(s >> i) & 1 for i in range(5)] for s in range(32)], dtype=int)
size = bits.sum(axis=1)
A = np.array([[0,0,0], [0,1,1], [1,0,1], [1,1,0], [1,1,1]])

def compositions(n, d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in compositions(n - i, d - 1):
                yield (i,) + tail

@lru_cache(None)
def margins(q):
    L = 6*q
    out = []
    for t in range(q):
        base = np.array([(-t) % q, t, t, t, (-2*t) % q])
        for z in compositions((L - int(base.sum())) // q, 5):
            out.append(base + q*np.array(z))
    v = np.array(out)
    assert np.all(v.sum(axis=1) == L) and not np.any((v @ A) % q)
    return v, v @ bits.T

def feasible(h, q):
    v, sub = margins(q)
    ri = np.flatnonzero(np.all(v <= h.sum(axis=1), axis=1))
    ci = np.flatnonzero(np.all(v <= h.sum(axis=0), axis=1))
    hJ = h @ bits.T
    result = []
    for i in ri:
        # Exact integral transportation criterion for all 32 column sets.
        bound = np.minimum(v[i, :, None], hJ).sum(axis=0)
        result.extend((int(i), int(j)) for j in ci[np.all(sub[ci] <= bound, axis=1)])
    return result

def witness(h, q, pair):
    v, _ = margins(q)
    r, c = v[list(pair)]
    g = nx.DiGraph()
    for i in range(5):
        g.add_edge(10, i, capacity=int(r[i]))
        g.add_edge(5+i, 11, capacity=int(c[i]))
        for j in range(5):
            g.add_edge(i, 5+j, capacity=int(h[i,j]))
    f, flow = nx.maximum_flow(g, 10, 11)
    x = np.array([[flow[i][5+j] for j in range(5)] for i in range(5)])
    assert f == 6*q == x.sum() and np.all(x <= h) and np.all(x >= 0)
    assert not np.any((x.sum(axis=0) @ A) % q) and not np.any((x.sum(axis=1) @ A) % q)
    ways = math.prod(math.comb(int(a), int(b)) for a,b in zip(h.flat,x.flat))
    return x.tolist(), ways

v, sub = margins(8)
assert len(v) == 595
idx = {tuple(r): i for i,r in enumerate(v)}
orbit = [sorted({idx[tuple(r[list((0,)+p+(4,))])] for p in it.permutations((1,2,3))}) for r in v]
pool = IDPool()
sat = Solver(name="g4")
cells = [[[pool.id() for k in range(7)] for j in range(5)] for i in range(5)]
for row in cells:
    for x in row:
        for a,b in zip(x,x[1:]):
            sat.add_clause([-b,a])
cnf = CardEnc.equals([a for row in cells for x in row for a in x],
                     bound=81, vpool=pool, encoding=EncType.cardnetwrk)
sat.append_formula(cnf.clauses)
del cnf

def lex_le(a,b):
    p = None
    for x,y in zip(a,b):
        if x == y:
            continue
        guard = [] if p is None else [-p]
        sat.add_clause(guard + [-x,y])
        z = pool.id()
        sat.add_clause(guard + [-x,z])
        sat.add_clause(guard + [y,z])
        p = z

def flat(rows):
    return [z for row in rows for cell in row for z in cell]

# The lexicographically least orbit representative satisfies all five comparisons.
tr = list(zip(*cells))
for mat in (cells,tr):
    for i in (1,2):
        lex_le(flat([mat[i]]), flat([mat[i+1]]))
lex_le(flat(cells), flat(tr))

@lru_cache(None)
def ge(I,J,t):
    # One-sided unary totalizer. A true threshold forces its SAT literal;
    # setting every literal to its exact threshold value is always allowed.
    rows = [i for i in range(5) if I >> i & 1]
    cols = [j for j in range(5) if J >> j & 1]
    if len(rows) == len(cols) == 1:
        return cells[rows[0]][cols[0]][t-1]
    if len(rows) > 1:
        K = sum(1 << i for i in rows[:len(rows)//2])
        P,Q = (K,J),(I^K,J)
    else:
        K = sum(1 << j for j in cols[:len(cols)//2])
        P,Q = (I,K),(I,J^K)
    pcap = 7*P[0].bit_count()*P[1].bit_count()
    qcap = 7*Q[0].bit_count()*Q[1].bit_count()
    z = pool.id()
    for u in range(max(0,t-qcap), min(t,pcap)+1):
        clause = [z]
        if u:
            clause.append(-ge(*P,u))
        if t-u:
            clause.append(-ge(*Q,t-u))
        sat.add_clause(clause)
    return z

area = size[:,None]*size[None,:]
floor = np.maximum(0,81-7*(25-area))
support = (v > 0) @ (1 << np.arange(5))
masks = np.arange(32)
inside = (masks[None,:] & ~support[:,None]) == 0
outside = np.max(v[:,None,:]*(1-bits[None,:,:]),axis=2)
def cuts(i,j):
    k = sub[i,:,None] + sub[j,None,:] - 49
    ok = (k >= floor) & inside[i,:,None] & inside[j,None,:] & (area > 0)
    # Choose a maximal maximizer of the cut violation inside both supports.
    # An excluded row with R[a] >= 7|J| could be added without decreasing it.
    ok &= (outside[i,:,None] < 7*size[None,:])
    ok &= (outside[j,None,:] < 7*size[:,None])
    I,J = np.nonzero(ok)
    return I,J,k[I,J]

seen = set()
reps = []
def block_orbit(i,j):
    a,b = min(orbit[i]), min(orbit[j])
    key = tuple(sorted((a,b)))
    if key in seen:
        return
    seen.add(key)
    reps.append(key)
    pairs = {(r,c) for r in orbit[i] for c in orbit[j]}
    pairs |= {(c,r) for r,c in list(pairs)}
    for r,c in sorted(pairs):
        I,J,k = cuts(r,c)
        # A pair known feasible for one matrix cannot have an unconditional blocker.
        assert np.all(k < 7*area[I,J])
        sat.add_clause([-ge(int(u),int(w),int(t)+1) for u,w,t in zip(I,J,k)])

best = None
steps = blocked = pauses = 0
status = "time budget"
while time.monotonic()-start < 215:
    sat.conf_budget(600)
    ans = sat.solve_limited()
    if ans is None:
        pauses += 1
        continue
    if not ans:
        status = "UNSAT: no avoiding h"
        break
    model = set(sat.get_model())
    h = np.array([[sum(z in model for z in x) for x in row] for row in cells])
    assert h.sum() == 81 and np.all((0 <= h) & (h <= 7))
    pairs = feasible(h,8)
    steps += 1
    if best is None or len(pairs) < best[0]:
        best = len(pairs), h.tolist(), pairs[:1]
    if not pairs:
        status = "avoiding h found"
        print("AVOIDING h =", h.tolist(), flush=True)
        for omit in range(25):
            M = 2*h+1
            M.flat[omit] -= 1
            assert M.sum() == 186 and M.max() <= 15
            p = feasible(M,16)
            print("omitted cell",divmod(omit,5),"feasible margin pairs",len(p),
                  "first (profile,indexed contribution)" if p else "EXACT N96 =",
                  witness(M,16,p[0]) if p else 0, flush=True)
        break
    sample = [pairs[k] for k in rng.choice(len(pairs),min(64,len(pairs)),replace=False)]
    rect = bits @ h @ bits.T
    def score(p):
        I,J,k = cuts(*p)
        slack = rect[I,J]-k-1
        assert np.all(slack >= 0)
        return (int(slack.min()) if len(slack) else 200,
                -int(np.count_nonzero(slack <= 1)), -len(slack))
    chosen = max(sample,key=score)
    old = len(seen)
    block_orbit(*chosen)
    assert len(seen) == old+1
    if steps <= 3 or steps % 25 == 0:
        print("step",steps,"feasible pairs",len(pairs),"minimum",best[0],
              "SAT variables",pool.top,"elapsed",round(time.monotonic()-start,1),flush=True)

print("status",status,"models",steps,"blocked orbits",len(reps),"budget pauses",pauses)
print("minimum feasible pairs, h, first pair:",best)
if best and best[0]:
    print("minimum-case witness and indexed contribution:",
          witness(np.array(best[1]),8,best[2][0]))
print("orbit representatives (margin indices, t then lexicographic composition order):",reps)
```
