```python
from itertools import combinations
from threading import Timer
from time import monotonic
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

V = tuple(range(14))
X, Y = V[:6], V[6:12]
ALL = (1 << 14) - 1
deletions = [sum(1 << v for v in S) for k in range(3) for S in combinations(V, k)]
assert len(deletions) == 106

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

def reach(rows, u, alive):
    seen = todo = 1 << u
    while todo:
        t = todo & -todo
        todo ^= t
        new = rows[t.bit_length()-1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def run(heads):
    start = monotonic()
    stop = start + 138
    ti, ci = iter(Y), iter(X)
    T = [12 if i == 2 else 13 if i == 5 else next(ti) for i in range(8)]
    C = [12 if i == heads[0] else 13 if i == heads[1] else next(ci) for i in range(8)]
    H = [(T[t], C[c]) for j in range(15) for t,c in [((j+1)//2, j//2)]]
    pool = IDPool()
    cnf = []
    def card(lits, k):
        cnf.extend(CardEnc.equals(lits, k, vpool=pool, encoding=EncType.seqcounter).clauses)

    A = {(i,j):pool.id() for i in V for j in V if i != j and (i in X or j in Y)}
    assert not (set(A) & set(H))
    card([A[x,y] for x in X for y in Y], 1)
    for u in V:
        card([l for (i,j),l in A.items() if i == u],
             (3 if u in X else 4) - sum(i == u for i,j in H))
        card([l for (i,j),l in A.items() if j == u],
             (3 if u in Y else 4) - sum(j == u for i,j in H))

    # Necessary directed cuts after deleting both hubs. No bridge is fixed.
    for side in (X, Y):
        for size in range(1, 7):
            for U in combinations(side, size):
                cnf.append([l for (i,j),l in A.items()
                            if (i in U and j in X+Y and j not in U if side == X
                                else j in U and i in X+Y and i not in U)])

    # Direct partition encoding: no pre-screened options, fragment
    # disjointness lemma, flow bounds, or restrictions on shore size.
    on = [pool.id() for _ in H]
    for e,(u,v) in enumerate(H):
        L, S, R = [[pool.id() for _ in V] for side in range(3)]
        for i in V:
            l,s,r = L[i],S[i],R[i]
            cnf.extend([[l,s,r],[-l,-s],[-l,-r],[-s,-r]])
        card(S, 2)
        cnf.extend([[-on[e],L[u]],[-on[e],R[v]]])
        for i,j in H:
            if (i,j) != (u,v):
                cnf.append([-L[i],-R[j]])
        for (i,j),l in A.items():
            cnf.append([-L[i],-R[j],-l])
    threshold = pool.id()
    for e,f in combinations(on, 2):
        cnf.append([-threshold,e,f])

    sat = Solver(name="g4", bootstrap_with=cnf)
    cuts = set()
    def query(assumptions, seconds, certificate=False):
        end = min(stop, monotonic()+seconds)
        while end > monotonic():
            timer = Timer(max(.001,end-monotonic()), sat.interrupt)
            timer.start()
            try:
                ans = sat.solve_limited(assumptions=assumptions, expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sat.clear_interrupt()
            if ans is None:
                return "UNKNOWN", []
            if not ans:
                return "UNSAT", sat.get_core() or []
            pos = {p for p in sat.get_model() if p > 0}
            arcs = H + [a for a,l in A.items() if l in pos]
            out, inc = [0]*14, [0]*14
            for i,j in arcs:
                out[i] |= 1 << j
                inc[j] |= 1 << i
            assert len(set(arcs)) == len(arcs) == 50
            assert [r.bit_count() for r in out] == [3]*6+[4]*8
            assert [r.bit_count() for r in inc] == [4]*6+[3]*6+[4]*2
            bad = set()
            for s in deletions:
                alive = ALL ^ s
                root = (alive & -alive).bit_length()-1
                for rev,rows in enumerate((out,inc)):
                    U = reach(rows,root,alive)
                    W = alive ^ U
                    if W:
                        if rev:
                            U,W = W,U
                        clause = tuple(sorted(l for (i,j),l in A.items()
                                              if U>>i&1 and W>>j&1))
                        assert not any(U>>i&1 and W>>j&1 for i,j in H)
                        bad.add(clause)
            if bad:
                assert not bad & cuts
                for clause in bad:
                    sat.add_clause(list(clause))
                cuts.update(bad)
                continue
            if certificate:
                cert = []
                for i,j in sorted(arcs):
                    out[i] ^= 1 << j
                    cert.append(((i,j),next((list(bits(s)) for s in deletions
                                             if not (s & ((1<<i)|(1<<j)))
                                             and not (reach(out,i,ALL^s)>>j&1)),None)))
                    out[i] ^= 1 << j
                print("strong model: (arc,separator), None means removable",cert,flush=True)
            return "SAT", []
        return "UNKNOWN", []

    print("heads",heads,"heavy indices 0..14:",H,flush=True)
    ans,_ = query([threshold], 35, True)
    print("direct >=14, all 36 bridge choices:",ans,"strength cuts",len(cuts),flush=True)

    def test(indices, seconds):
        status,core = query([on[e] for e in indices],seconds)
        return status,sorted(on.index(l) for l in core)
    def shrink(indices):
        core = list(indices)
        for e in indices:
            if e in core:
                res,smaller = test([f for f in core if f != e],2)
                if res == "UNSAT":
                    core = smaller
        return core

    full = list(range(15))
    ans15,core = test(full,15)
    print("direct 15:",ans15,flush=True)
    if ans15 == "UNSAT":
        core = shrink(core)
        print("incompatible heavy subset, bridge arbitrary:",core,flush=True)
        other,core2 = test([e for e in full if e not in core],10)
        if other == "UNSAT":
            print("disjoint incompatible heavy subset:",shrink(core2),flush=True)
        elif ans == "UNKNOWN":
            for e in core:
                res,_ = test([f for f in full if f != e],4)
                print("omit only",e,res,flush=True)

    # Non-vacuity control: independently request a strongly 3-connected
    # completion for each fixed bridge, with no criticality requirement.
    counts = Counter()
    for x in X:
        for y in Y:
            status,_ = query([A[x,y],-threshold]+[-w for w in on],2)
            counts[status] += 1
    print("strong baseline by bridge",dict(counts),"cuts",len(cuts),
          "seconds",round(monotonic()-start,2),flush=True)
    sat.delete()

run((0,7))
run((5,2))
```
