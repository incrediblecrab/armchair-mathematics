```python
from itertools import combinations, islice, pairwise
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

start = monotonic()
seed = [int(x, 16) for x in
        "0 1 3 7 f 1f 3f 19 99 199 399 780 f99 800 3f80 7f80 e800 1e800 3e800 7e800 66 1f2000 300066 700066 ff2000 1f00066 3ff2000".split()]
P = (0, 8, 1, 7, 2, 6, 3, 5, 4)
Q = tuple(8-x for x in P)
C = (0, 1, 2, 3, 0)
assert len(seed) == 27 and all(m < 1 << j for j, m in enumerate(seed))

def matrix(masks):
    return np.array([[bool(masks[max(i,j)] & (1 << min(i,j))) for j in range(len(masks))]
                     for i in range(len(masks))], dtype=bool)

def batches(n, k):
    source = combinations(range(n), k)
    while chunk := list(islice(source, 40000)):
        yield np.asarray(chunk, dtype=np.int16)

def certificate(masks):
    r = matrix(masks)
    counts, totals = [0, 0, 0], [0, 0]
    for k, patterns, side in [(9, (P,Q), 0), (4, (C,), 1)]:
        for x in batches(len(masks), k):
            totals[side] += len(x)
            for s, order in enumerate(patterns):
                ok = np.ones(len(x), dtype=bool)
                for i,j in pairwise(order):
                    edge = r[x[:,i], x[:,j]]
                    ok &= edge if side == 0 else ~edge
                counts[2*side+s] += int(ok.sum())
    ans = (sum(m.bit_count() for m in masks), totals, counts)
    print("certificate (red edges, subset counts, ordinary/reflected/blue counts):", ans, flush=True)
    assert counts == [0,0,0]
    return ans

certificate(seed)
red = matrix(seed)
FULL = (1 << 27)-1

# For each gap and each projected clause, intersect the vertex masks of ALL
# its old-vertex witnesses. Deleting d preserves the clause iff bit d is zero.
# FULL is also the sentinel for a clause that has no witnesses.
def single_table(k, patterns, color):
    table = np.full((28, 27*27), FULL, dtype=np.uint32)
    templates = []
    for order in patterns:
        edges = list(pairwise(order))
        for t in range(k):
            old = lambda v: v - int(v > t)
            fixed = [(old(i),old(j)) for i,j in edges if t not in (i,j)]
            nbr = [old(j if i == t else i) for i,j in edges if t in (i,j)]
            templates.append((t, fixed, nbr[0], nbr[-1]))
    for x in batches(27, k-1):
        col = x.T
        vertices = np.bitwise_or.reduce(np.uint32(1) << x.astype(np.uint32), axis=1)
        edge = {(i,j): color[col[i],col[j]] for _,fixed,_,_ in templates for i,j in fixed}
        for t, fixed, a, b in templates:
            ok = edge[fixed[0]].copy()
            for e in fixed[1:]:
                ok &= edge[e]
            idx = np.flatnonzero(ok)
            if not len(idx):
                continue
            u, v = col[a,idx], col[b,idx]
            key = np.minimum(u,v)*27 + np.maximum(u,v)
            lo = col[t-1,idx]+1 if t else np.zeros(len(idx), dtype=np.int16)
            hi = col[t,idx] if t < k-1 else np.full(len(idx), 27, dtype=np.int16)
            wit = vertices[idx]
            for g in range(int(lo.min()), int(hi.max())+1):
                use = (lo <= g) & (g <= hi)
                np.bitwise_and.at(table[g], key[use], wit[use])
    return table

tables = [(single_table(9, (P,Q), red), -1), (single_table(4, (C,), ~red), 1)]

def one_cnf(d, h):
    g = h + int(d >= 0 and h > d)
    cnf = []
    for tab, sign in tables:
        row = tab[g]
        keep = (row != FULL) if d < 0 else ((row & (1 << d)) == 0)
        for key in np.flatnonzero(keep):
            u,v = divmod(int(key), 27)
            cnf.append([sign*(1+u)] if u == v else [sign*(1+u), sign*(1+v)])
    return cnf

def layout(d, positions):
    old = iter(i for i in range(27) if i != d)
    labels = [-1-positions.index(i) if i in positions else next(old) for i in range(28)]
    fixed = [[False]*28 for _ in range(28)]
    var = [[0]*28 for _ in range(28)]
    for i,j in combinations(range(28),2):
        a,b = sorted((labels[i], labels[j]))
        if a >= 0:
            fixed[i][j] = fixed[j][i] = bool(seed[b] & (1 << a))
        else:
            var[i][j] = var[j][i] = 55 if b < 0 else (-1-a)*27 + b+1
    return fixed, var

def realization(fixed, var, model):
    pos = {v for v in model if v > 0}
    return [[fixed[i][j] or var[i][j] in pos for j in range(28)] for i in range(28)]

def survivor(d, positions, r):
    masks = [sum(1 << i for i in range(j) if r[i][j]) for j in range(28)]
    print("SURVIVOR deleted, inserted:", d, positions, "masks:", " ".join(f"{m:x}" for m in masks), flush=True)
    assert certificate(masks)[1] == [6906900,20475]

single_sat = []
for h in range(28):
    with Minisat22(bootstrap_with=one_cnf(-1,h)) as s:
        if s.solve():
            single_sat.append(h)
            survivor(-1, [h], realization(*layout(-1,[h]), s.get_model()))
print("intact seed: SAT gaps", single_sat, "UNSAT gaps", 28-len(single_sat), flush=True)

# Increasing outer-edge width: the longest path starting i,j extends the
# best previously seen path starting j,t with i<t<j; symmetrically for j,i.
def red_cuts(r, var):
    low = [(i,) for i in range(28)]
    high = low.copy()
    cuts = set()
    for width in range(1,28):
        for i in range(28-width):
            j = i+width
            if not r[i][j]:
                continue
            a, b = (i,)+high[j], (j,)+low[i]
            if len(a) > len(low[i]):
                low[i] = a
            if len(b) > len(high[j]):
                high[j] = b
            for path, order in ((a,P), (b,Q)):
                if len(path) >= 9:
                    w = path[:9]
                    z = sorted(w)
                    assert w == tuple(z[t] for t in order)
                    clause = tuple(sorted(-var[u][v] for u,v in pairwise(w) if var[u][v]))
                    assert clause
                    cuts.add(clause)
    return cuts

def pairs_for(d):
    stats = Counter()
    cnfs = [one_cnf(d,h) for h in range(27)]
    viable = []
    for cnf in cnfs:
        with Minisat22(bootstrap_with=cnf) as s:
            viable.append(s.solve())
    stats["viable_single_gaps"] = sum(viable)
    for h in range(27):
        for k in range(h,27):
            if not (viable[h] and viable[k]):
                stats["UNSAT_by_one_gap"] += 1
                continue
            positions = [h,k+1]
            fixed, var = layout(d, positions)
            cnf = cnfs[h] + [[x+27 if x>0 else x-27 for x in c] for c in cnfs[k]]
            old = [i for i in range(28) if i not in positions]
            for i,j in combinations(old,2):
                z = sorted((*positions,i,j))
                es = list(pairwise(z+[z[0]]))
                if not any(fixed[u][v] for u,v in es):
                    cnf.append([var[u][v] for u,v in es if var[u][v]])
            with Minisat22(bootstrap_with=cnf) as s:
                rounds = 0
                while s.solve():
                    r = realization(fixed, var, s.get_model())
                    cuts = red_cuts(r, var)
                    if not cuts:
                        survivor(d, positions, r)
                        stats["SAT"] += 1
                        break
                    rounds += 1
                    for clause in sorted(cuts):
                        s.add_clause(clause)
                else:
                    stats["UNSAT_after_red_cuts" if rounds else "UNSAT_before_red_cuts"] += 1
                stats["cut_rounds"] += rounds
    assert sum(stats[x] for x in ("UNSAT_by_one_gap","UNSAT_before_red_cuts","UNSAT_after_red_cuts","SAT")) == 378
    return stats

if not single_sat:
    total = Counter()
    for d in range(27):
        stats = pairs_for(d)
        total.update(stats)
        print("deleted", d, dict(stats), flush=True)
    print("all 10206 pairs:", dict(total), "elapsed seconds:", round(monotonic()-start,1), flush=True)
```
