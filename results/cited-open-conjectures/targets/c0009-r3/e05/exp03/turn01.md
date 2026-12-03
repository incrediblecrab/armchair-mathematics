```python
from itertools import combinations, product
from math import comb
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

pairs = list(combinations(range(11), 2))
idx = {e: k for k, e in enumerate(pairs)}
square = [(0, 3), (3, 6), (6, 9), (0, 9)]
rank = [0, 9, 1, 8, 2, 7, 3, 6, 4, 5]
T = 166

def signvar(e, s):
    return 1 + 2 * idx[e] + s

def present(e):
    return 111 + idx[e]

edge = np.zeros((22, 22), dtype=np.uint8)
for u, v in combinations(range(22), 2):
    i, j = sorted((min(u, 21-u), min(v, 21-v)))
    edge[u, v] = edge[v, u] = (T if i == j else
        signvar((i, j), int((u >= 11) != (v >= 11))))

sets = np.fromiter(combinations(range(22), 10),
                   dtype=np.dtype((np.uint8, (10,))), count=comb(22, 10))
paths = edge[sets[:, rank[:-1]], sets[:, rank[1:]]]
triples = list(combinations(range(22), 3))
assert len(sets) == 646646 and len(triples) == 1540

def base(m):
    pool = IDPool(start_from=T+1)
    f = [[T]]
    for e in pairs:
        a, b, p = signvar(e, 0), signvar(e, 1), present(e)
        f.extend([[-a, -b], [-a, p], [-b, p], [a, b, -p]])
    for i, j, k in combinations(range(11), 3):
        for s, t in product(range(2), repeat=2):
            f.append([-signvar((i,j),s), -signvar((j,k),t),
                      -signvar((i,k),s^t)])
    for e in square:
        f.append([present(e)])
    for e in [(0,6), (3,9)]:
        f.append([-present(e)])
    for ss in product(range(2), repeat=4):
        if sum(ss) % 2 == 0:
            f.append([-signvar(e,s) for e,s in zip(square,ss)])
    for i in range(11):
        incident = [present(e) for e in pairs if i in e]
        for nine in combinations(incident, 9):
            f.append([-p for p in nine])
    f += CardEnc.equals([present(e) for e in pairs], bound=m, vpool=pool,
                        encoding=EncType.seqcounter).clauses
    return pool, f

def peel_constraints(m, pool):
    f = []
    def AND(a,b):
        if a == -T or b == -T or a == -b: return -T
        if a == T or a == b: return b
        if b == T: return a
        c = pool.id()
        f.extend([[-c,a],[-c,b],[c,-a,-b]])
        return c
    def OR(a,b):
        return -AND(-a,-b)
    alive = {(i,j):-int(edge[i,j]) for i,j in combinations(range(22),2)}
    lo, hi = 0, 21
    empty = []
    for r in range(8):
        nxt = {}
        if r % 2 == 0:
            scans = [[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
        else:
            scans = [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)]
        for scan in scans:
            seen = -T
            for e in scan:
                a = alive[e]
                # Everything except the farthest surviving neighbor stays.
                if r < 7:
                    nxt[e] = AND(a,seen)
                else:
                    f.append([-a,-seen])
                seen = OR(seen,a)
            empty.append(-seen)
        if r % 2 == 0: lo += 1
        else: hi -= 1
        alive = nxt
    # Each nonempty scan deletes exactly one red edge; an edge surviving
    # eight rounds would extend outwards by eight alternating red edges.
    assert len(empty) == 140
    slack = 2*m - 80
    if slack == 0:
        f.extend([[-a] for a in empty])
    else:
        f += CardEnc.atmost(empty, bound=slack, vpool=pool,
                            encoding=EncType.seqcounter).clauses
    return f

def checked_model(sol, m):
    mask = np.zeros(T+1, dtype=bool)
    for lit in sol.get_model():
        if 0 < lit <= T: mask[lit] = True
    blue = mask[edge].copy()
    np.fill_diagonal(blue, False)
    assert np.array_equal(blue, blue[::-1,::-1])
    assert np.all(np.diag(blue[:,::-1])) and blue.sum() == 2*(11+2*m)
    assert max(blue.sum(axis=0)) <= 9
    assert not any(blue[i,j] and blue[j,k] and blue[i,k] for i,j,k in triples)
    word = ''.join('0' if mask[signvar(e,0)] else
                   '1' if mask[signvar(e,1)] else '.' for e in pairs)
    bad = np.flatnonzero(~mask[paths].any(axis=1))
    return word, blue, bad

def search(m, seconds):
    deadline = monotonic() + seconds
    pool, f = base(m)
    rng = np.random.default_rng(4130+m)
    best = None
    nmodels = ncuts = 0
    peeled = False
    with Solver(name='cadical195', bootstrap_with=f) as sol:
        while monotonic() < deadline:
            if nmodels == 5 and not peeled:
                sol.append_formula(peel_constraints(m, pool))
                peeled = True
            sol.conf_budget(2000)
            ans = sol.solve_limited()
            if ans is None:
                continue
            if ans is False:
                print("UNSAT", m, "models", nmodels, "path clauses", ncuts,
                      "peels", peeled, "closest", best, flush=True)
                return
            word, blue, bad = checked_model(sol, m)
            nmodels += 1
            if best is None or len(bad) < best[0]:
                best = (len(bad), word)
            if not len(bad):
                counts = []
                for p in [rank, [9-x for x in rank]]:
                    hit = np.ones(len(sets), dtype=bool)
                    for x,y in zip(p,p[1:]):
                        hit &= ~blue[sets[:,x], sets[:,y]]
                    counts.append(int(hit.sum()))
                assert counts == [0,0]
                print("SURVIVOR", m, word, "lexicographic pair order;",
                      "blue triangles 0/1540; red paths", counts, "/646646",
                      flush=True)
                return
            sample = rng.choice(bad, size=min(240,len(bad)), replace=False)
            for k in sample:
                sol.add_clause(paths[k].tolist())
            ncuts += len(sample)
        print("UNKNOWN", m, "models", nmodels, "path clauses", ncuts,
              "peels", peeled, "closest (ordinary red count, quotient)", best,
              flush=True)

for m in (40,41,42):
    search(m, 85)
```
