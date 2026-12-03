```python
from itertools import combinations
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
rng = np.random.default_rng(41366)
V = range(1, 29)
edges = list(combinations(V, 2))
idx = np.zeros((29, 29), dtype=np.int16)
for t, (i, j) in enumerate(edges, 1):
    idx[i, j] = idx[j, i] = t

Q = 376740
S = np.array(list(combinations(V, 6)), dtype=np.int16)
assert S.shape == (Q, 6)
a, b, c, d, e, f = S.T
C = np.stack([idx[a,b], idx[b,c], idx[c,d], idx[d,e], idx[e,f], idx[a,f]])
P = np.stack([idx[a,f], idx[b,f], idx[b,e], idx[c,e], idx[c,d]])

def defects(x):
    return np.flatnonzero(x[C].all(axis=0)), np.flatnonzero(~x[P].any(axis=0))

def independent(x):
    red = {edge for t, edge in enumerate(edges, 1) if x[t]}
    mc, ap = [], []
    for a,b,c,d,e,f in combinations(V, 6):
        if all(edge in red for edge in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f))):
            mc.append((a,b,c,d,e,f))
        if all(edge not in red for edge in ((a,f),(b,f),(b,e),(c,e),(c,d))):
            ap.append((a,b,c,d,e,f))
    return mc, ap

flips = {(i,j) for i,js in {
    1:(25,26), 2:(7,8), 3:(8,), 4:(6,7,8,25,26), 5:(6,7,8,9,25,26),
    21:(25,27), 22:(25,26,27), 23:(25,26)
}.items() for j in js}

def duplicate(v, mutual):
    x = np.zeros(379, dtype=bool)
    for t,(i,j) in enumerate(edges, 1):
        u, w = i - (i > v), j - (j > v)
        x[t] = mutual if u == w else ((w-u >= 5) ^ ((u,w) in flips))
    return x

# Generate phases, and collect original clauses violated by any starting phase.
active = [np.zeros(Q, dtype=bool), np.zeros(Q, dtype=bool)]
seeds = []
for v in range(1, 28):
    for mutual in (False, True):
        x = duplicate(v, mutual)
        h = defects(x)
        seeds.append((sum(map(len,h)), v, mutual, x))
        for mask, hits in zip(active, h):
            mask[hits] = True
seeds.sort(key=lambda t: t[:3])
best, bv, bm, bestx = seeds[0]
print("best duplication", (best,bv,bm), "seed-clause counts",
      [int(m.sum()) for m in active], flush=True)

def literals(x):
    return [t if x[t] else -t for t in range(1,379)]

def clause(k, q):
    return (-C[:,q] if k == 0 else P[:,q]).tolist()

def allclauses():
    for q in range(Q):
        yield clause(0,q)
        yield clause(1,q)

with Glucose4(with_proof=True) as g:
    g.add_clause([378,-378])  # Allocate all edge variables; fixes no colour.
    for k in range(2):
        for q in np.flatnonzero(active[k]):
            g.add_clause(clause(k,q))
    g.set_phases(literals(bestx))

    # Incrementally find a useful subformula. Every model is separated against
    # ALL sextuples. UNSAT of any subformula suffices if its proof checks.
    timer = Timer(max(1, 165 - (monotonic()-start)), g.interrupt)
    timer.daemon = True
    timer.start()
    rounds = 0
    ans = None
    try:
        while monotonic()-start < 165:
            ans = g.solve_limited(expect_interrupt=True)
            if ans is not True:
                break
            pos = {z for z in g.get_model() if z > 0}
            x = np.array([t in pos for t in range(379)], dtype=bool)
            hits = defects(x)
            val = sum(map(len,hits))
            rounds += 1
            if val < best:
                best, bestx = val, x.copy()
                print("improved", rounds, "MC/AP", tuple(map(len,hits)), flush=True)
            if val == 0:
                break
            for k, hh in enumerate(hits):
                assert not active[k][hh].any()
                if len(hh) > 400:
                    hh = rng.choice(hh, size=400, replace=False)
                for q in hh:
                    g.add_clause(clause(k,q))
                active[k][hh] = True
            if rounds % 16 == 0:
                # Phases only. No assumptions, units, or frozen assignments.
                phase = bestx if rounds % 48 else seeds[int(rng.integers(10))][3]
                g.set_phases(literals(phase))
            ans = None
    finally:
        timer.cancel()
        timer.join()
        g.clear_interrupt()

    print("refinement rounds", rounds, "active MC/AP clauses",
          [int(m.sum()) for m in active], "status", ans, flush=True)

    if ans is None:
        # Keep the learned clauses and finish this run on the literal full CNF.
        for k in range(2):
            for q in np.flatnonzero(~active[k]):
                g.add_clause(clause(k,q))
            active[k][:] = True
        assert sum(int(m.sum()) for m in active) == 753480 and g.nof_vars() == 378
        g.set_phases(literals(bestx))
        timer = Timer(max(1, 250 - (monotonic()-start)), g.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = g.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            g.clear_interrupt()
        if ans is True:
            pos = {z for z in g.get_model() if z > 0}
            bestx = np.array([t in pos for t in range(379)], dtype=bool)
            best = 0
    print("SAT status", ans, "statistics", g.accum_stats(), flush=True)

    if ans is False:
        proof = g.get_proof()
        checked = 0
        certified = False
        with Minisat22(bootstrap_with=allclauses()) as verifier:
            for line in proof:
                if monotonic()-start > 284:
                    break
                if line.startswith("d "):
                    continue
                row = list(map(int,line.split()))
                assert row and row[-1] == 0
                cl = row[:-1]
                ok, _ = verifier.propagate(assumptions=[-z for z in cl])
                if ok:
                    print("RUP failure at addition", checked+1, flush=True)
                    break
                checked += 1
                if not cl:
                    certified = True
                    break
                verifier.add_clause(cl)
        print("proof lines", len(proof), "verified additions", checked,
              "verified empty clause", certified, flush=True)

    rc, bp = independent(bestx)
    assert len(rc)+len(bp) == best
    print("best independent counts (sextuples, MC, AP)", (Q,len(rc),len(bp)))
    if not rc and not bp:
        print("RED =", [e for t,e in enumerate(edges,1) if bestx[t]])
    else:
        near = min(seeds, key=lambda s: np.count_nonzero(s[3] != bestx))
        print("near miss only: duplicate old vertex", near[1], "mutual red", near[2],
              "then flip", [edges[t-1] for t in np.flatnonzero(near[3] != bestx)])
        print("red MC sextuples", rc, "blue AP sextuples", bp)
```
