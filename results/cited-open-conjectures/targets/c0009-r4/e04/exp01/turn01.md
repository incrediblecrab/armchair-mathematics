```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import random
import numpy as np
from pysat.solvers import Minisat22
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

N = 40
edges = list(combinations(range(N), 2))
E = np.zeros((N, N), dtype=np.int32)
for k, (i, j) in enumerate(edges, 1):
    E[i, j] = E[j, i] = k
eid = E.tolist()
rng = random.Random(470105)
nrng = np.random.default_rng(470105)
five = np.array(list(combinations(range(N), 5)), dtype=np.int16)
perim = E[five, np.roll(five, -1, axis=1)].astype(np.int16)
del five

# Absolute linear order for red; never rotate a red test.
def red_tables(B):
    n = len(B)
    L = np.zeros((11, n, n), dtype=np.int64)
    R = np.zeros_like(L)
    L[1] = R[1] = np.triu(np.ones((n, n), dtype=np.int64))
    for w in range(1, n):
        i = np.arange(n-w)
        j = i+w
        red = ~B[i, j]
        L[2:, i, j] = L[2:, i, j-1] + red * R[1:-1, i+1, j]
        R[2:, i, j] = R[2:, i+1, j] + red * L[1:-1, i, j-1]
    return L, R

def path_cuts(B):
    L, R = red_tables(B)
    roots = []
    for i, j in edges:
        if not B[i, j]:
            if R[9, i+1, j]:
                roots.append((i, j, 0))
            if L[9, i, j-1]:
                roots.append((i, j, 1))
    rng.shuffle(roots)
    cuts = []
    for i, j, rev in roots[:450]:
        path = [j, i] if rev else [i, j]
        a, b = (i, j-1) if rev else (i+1, j)
        low = bool(rev)
        for k in range(9, 1, -1):
            if low:
                opts = [h for h in range(a+1, b+1)
                        if not B[a, h] and R[k-1, a+1, h]]
                h = rng.choice(opts)
                a, b = a+1, h
            else:
                opts = [h for h in range(a, b)
                        if not B[h, b] and L[k-1, h, b-1]]
                h = rng.choice(opts)
                a, b = h, b-1
            path.append(h)
            low = not low
        cuts.append([eid[x][y] for x, y in zip(path, path[1:])])
    return cuts, int(L[10, :, -1].sum()), int(R[10, 0, :].sum())

# Independent certificate: fix the first outer edge, then sum over each
# possible next vertex. For blue, count increasing four-edge walks by A^4.
def certificate(B):
    n = len(B)
    @lru_cache(None)
    def inner(i, j, lastlow, remaining):
        if not remaining:
            return 1
        if j-i-1 < remaining:
            return 0
        if lastlow:
            return sum(inner(i, h, False, remaining-1)
                       for h in range(i+1, j) if not B[i, h])
        return sum(inner(h, j, True, remaining-1)
                   for h in range(i+1, j) if not B[h, j])
    I, R = (sum(inner(i, j, side, 8)
                for i, j in combinations(range(n), 2) if not B[i, j])
            for side in (False, True))
    A = np.triu(B.astype(np.int64), 1)
    return I, R, int((np.linalg.matrix_power(A, 4)*A).sum())

def check_counter():
    for n in (10, 13, 16):
        for p in (0., .25, .6, 1.):
            a = np.triu(nrng.random((n, n)) < p, 1)
            B = a | a.T
            I = R = C = 0
            alt = (0, 9, 1, 8, 2, 7, 3, 6, 4, 5)
            for s in combinations(range(n), 10):
                for rev in (0, 1):
                    t = [s[9-i if rev else i] for i in alt]
                    hit = not any(B[i, j] for i, j in zip(t, t[1:]))
                    if rev: R += hit
                    else: I += hit
            for s in combinations(range(n), 5):
                C += int(all(B[s[i-1], s[i]] for i in range(5)))
            L, T = red_tables(B)
            assert (I, R, C) == certificate(B)
            assert (I, R) == (L[10, :, -1].sum(), T[10, 0, :].sum())
check_counter()

def branch(u, v, inside, outside, seconds):
    stop = monotonic() + seconds
    pool = IDPool(start_from=781)
    A = list(range(u+1, v))
    D = list(range(v+1, N)) + list(range(u))
    others = A+D
    s = Minisat22()
    add = s.add_clause
    def bound(lits, lo, hi):
        if lo:
            s.append_formula(CardEnc.atleast(lits, bound=lo, vpool=pool,
                                             encoding=EncType.seqcounter).clauses)
        if hi < len(lits):
            s.append_formula(CardEnc.atmost(lits, bound=hi, vpool=pool,
                                            encoding=EncType.seqcounter).clauses)
    common = {x: pool.id() for x in others}
    add([eid[u][v]])
    for x, z in common.items():
        a, b = eid[u][x], eid[v][x]
        add([-z, a]); add([-z, b]); add([z, -a, -b])
    for arc, c in ((A, inside), (D, outside)):
        bound([common[x] for x in arc], c, c)
    for start, end, arc, opp in ((u, v, A, outside), (v, u, D, inside)):
        if opp:
            for x, y in combinations(arc, 2):
                add([-eid[start][x], -eid[x][y], -eid[y][end]])

    def anchor(w, z, before, after):
        seq = list(range(w+1, N))+list(range(w))
        lab = {x: [pool.id() for _ in range(3)] for x in seq}
        bound([eid[w][x] for x in seq], 25, 27)
        for x in seq:
            row = lab[x]
            add([-eid[w][x], *row])
            for t in row:
                add([-t, eid[w][x]])
            for t, h in combinations(row, 2):
                add([-t, -h])
        for h in range(3):
            bound([lab[x][h] for x in seq], 0, 9)
        for x, y in combinations(seq, 2):
            for h in range(3):
                for k in range(h+1):
                    add([-lab[x][h], -lab[y][k], -eid[x][y]])
        levels = [h for h in range(3)
                  if before <= 9*h and after <= 9*(2-h)]
        assert len(levels) == 1
        h = levels[0]
        add([lab[z][h]])
        for x in others:
            if before == 9*h:
                for k in range(h):
                    add([-lab[x][k], common[x]])
            if after == 9*(2-h):
                for k in range(h+1, 3):
                    add([-lab[x][k], common[x]])
    anchor(u, v, inside, outside)
    anchor(v, u, outside, inside)

    # Sound propagation aid: Boolean lower bounds on longest red paths
    # growing inward, in addition to the concrete lazy path clauses.
    def red_propagator():
        ll, rr = {}, {}
        for w in range(1, N):
            for i in range(N-w):
                j = i+w
                for d, parent in ((ll, rr), (rr, ll)):
                    same = (i, j-1) if d is ll else (i+1, j)
                    flip = (i+1, j) if d is ll else (i, j-1)
                    for k in range(2, min(10, w+1)+1):
                        rhs = [] if k == 10 else [pool.id()]
                        if rhs:
                            d[i, j, k] = rhs[0]
                        if (*same, k) in d:
                            add([-d[*same, k], *rhs])
                        if k == 2:
                            add([eid[i][j], *rhs])
                        elif (*flip, k-1) in parent:
                            add([eid[i][j], -parent[*flip, k-1], *rhs])

    rounds = rc = bc = 0
    best = None
    status = "UNKNOWN"
    try:
        while monotonic() < stop:
            s.conf_budget(180)
            ans = s.solve_limited()
            if ans is None:
                continue
            if ans is False:
                status = "UNSAT"
                break
            rounds += 1
            m = np.zeros(781, dtype=np.bool_)
            positives = [x for x in s.get_model() if 0 < x <= 780]
            m[positives] = True
            B = m[E]
            cuts, I, R = path_cuts(B)
            bad = np.flatnonzero(m[perim].all(axis=1))
            C = len(bad)
            score = I+R+C
            if best is None or score < sum(best):
                best = (I, R, C)
            if score == 0:
                assert certificate(B) == (0, 0, 0)
                rows = [sum(1 << j for j in range(N) if B[i, j])
                        for i in range(N)]
                print("WITNESS full symmetric blue masks; bit j = edge to j:",
                      rows, "certificate", certificate(B), flush=True)
                status = "WITNESS"
                break
            if C > 1600:
                bad = nrng.choice(bad, 1600, replace=False)
            s.append_formula(cuts)
            s.append_formula((-perim[bad]).tolist())
            rc += len(cuts); bc += len(bad)
            if rounds == 3:
                red_propagator()
        return status, rounds, rc, bc, best
    finally:
        s.delete()

pairs = [(u, v) for u, v in edges if (u, v) <= (39-v, 39-u)]
def admissible(u, v, p, q):
    return (0 <= p <= v-u-1 and 0 <= q <= 39-(v-u)
            and 10 <= p+q <= 18 and (not p or not q or max(p, q) <= 9))
inventory = Counter()
for u, v in pairs:
    for p in range(19):
        for q in range(19):
            if admissible(u, v, p, q):
                inventory["both" if p and q else "inside" if p else "outside"] += 1
print("reflection representatives:", len(pairs), "admissible count branches:",
      dict(inventory), flush=True)

pilot = [(0,19,18,0), (0,19,9,9), (10,29,18,0), (10,29,9,9),
         (0,10,9,1), (0,10,9,9), (0,1,0,18), (19,20,0,18),
         (0,39,10,0), (0,39,18,0), (4,23,5,5), (8,28,0,18)]
deadline = monotonic()+235
for u, v, p, q in pilot:
    assert (u, v) in pairs and admissible(u, v, p, q)
    left = deadline-monotonic()
    if left < 1:
        break
    out = branch(u, v, p, q, min(19, left))
    print("(u,v,inside,outside)", (u,v,p,q),
          "status, models, red cuts, blue cuts, best exact counts:", out,
          flush=True)
    if out[0] == "WITNESS":
        break
```
