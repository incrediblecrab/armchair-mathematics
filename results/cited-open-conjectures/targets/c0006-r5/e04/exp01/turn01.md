```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from collections import Counter
import numpy as np
from pysat.solvers import Glucose4, Minisat22

N = 28
V = range(N)
SIX = np.array(list(combinations(V, 6)), dtype=np.int16)
AP = ((0, 5), (1, 5), (1, 4), (2, 4), (2, 3))
assert len(SIX) == 376740

@lru_cache(None)
def pair_orders(a, b):
    # For each interleaving of two blue cliques, find the minimal sets of
    # forward crossing edges that must be hit by red to destroy every AP6.
    out = []
    for lo in combinations(range(a + b), a):
        hi = sorted(set(range(a + b)) - set(lo))
        edge = {(x, y): 1 << (i*b+j) for i, x in enumerate(lo)
                for j, y in enumerate(hi) if x < y}
        forward = sum(edge.values())
        hits = set()
        for t in combinations(range(a+b), 6):
            h = sum(edge.get((t[i], t[j]), 0) for i, j in AP)
            if not h:
                break
            hits.add(h)
        else:
            minimal = []
            for h in sorted(hits, key=int.bit_count):
                if not any((g & h) == g for g in minimal):
                    minimal.append(h)
            out.append((forward, minimal))
    return out

def run(sizes, deadline):
    groups, rank = [], []
    for r, a in enumerate(sizes):
        groups.append(list(range(len(rank), len(rank)+a)))
        rank.extend([r]*a)
    nv, clauses = 1, [[1]]
    def var():
        nonlocal nv
        nv += 1
        return nv
    def clean(ls):
        z = set(ls)
        if 1 in z or any(-x in z for x in z):
            return None
        return tuple(sorted(z - {-1}))
    def add(*ls):
        c = clean(ls)
        if c is not None:
            clauses.append(c)

    lt, red = {}, {}
    for G in groups:
        for i, j in combinations(G, 2):
            lt[i,j], lt[j,i] = 1, -1
            red[i,j] = red[j,i] = -1
    for p, q in combinations(range(6), 2):
        A, B = groups[p], groups[q]
        pairs = [(i,j) for i in A for j in B]
        opts = pair_orders(len(A), len(B))
        assert opts
        allbits = (1 << len(pairs)) - 1
        always, ever = allbits, 0
        for f, _ in opts:
            always &= f
            ever |= f
        special = q == p+1 or (p,q) == (0,5)
        for k, (i,j) in enumerate(pairs):
            bit = 1 << k
            x = 1 if always & bit else (-1 if not ever & bit else var())
            lt[i,j], lt[j,i] = x, -x
            e = var() if special and x != -1 else x
            red[i,j] = red[j,i] = e
            if special:
                add(-e, x)
        selectors = []
        for f, hits in opts:
            s = var() if len(opts) > 1 else 1
            selectors.append(s)
            for k, ij in enumerate(pairs):
                x = lt[ij]
                if abs(x) != 1:
                    add(-s, x if f >> k & 1 else -x)
            if special:
                for h in hits:
                    add(-s, *(red[ij] for k, ij in enumerate(pairs)
                              if h >> k & 1))
        add(*selectors)
    for i,j,k in combinations(V, 3):
        add(-lt[i,j], -lt[j,k], lt[i,k])
        add(lt[i,j], lt[j,k], -lt[i,k])

    # Exact Boolean products for reachability through consecutive ranks.
    reach = {(s,j): red[s,j] for s in groups[0] for j in groups[1]}
    for r in range(1, 6):
        for j in groups[r]:
            add(*(red[i,j] for i in groups[r-1]))
            if r >= 2:
                for s in groups[0]:
                    paths = []
                    for i in groups[r-1]:
                        u, v = reach[s,i], red[i,j]
                        if -1 in (u,v):
                            continue
                        w = var()
                        add(-w,u); add(-w,v); add(-u,-v,w)
                        paths.append(w)
                    y = reach[s,j] = var()
                    for w in paths:
                        add(-w,y)
                    add(-y,*paths)
            add(*(reach[s,j] for s in groups[0]))
    for s in groups[0]:
        for j in groups[5]:
            e, x, y = red[s,j], lt[s,j], reach[s,j]
            add(-e,-y); add(-x,y,e)

    def verify_unsat(proof, end):
        # Independent RUP replay; ignoring deletions preserves RUP.
        checked = 0
        with Minisat22(bootstrap_with=clauses) as ck:
            for line in proof + ["0"]:
                if monotonic() > end:
                    return "replay timeout", checked
                if line.startswith("d"):
                    continue
                c = list(map(int, line.split()))
                assert c.pop() == 0
                ok, _ = ck.propagate(assumptions=[-x for x in c])
                if ok:
                    return "non-RUP step", (checked, c[:12])
                checked += 1
                if not c:
                    return "checked UNSAT", checked
                ck.add_clause(c)
        raise AssertionError("no contradiction")

    rounds = cuts = 0
    known = set()
    with Glucose4(bootstrap_with=clauses, with_proof=True) as sat:
        while monotonic() < deadline:
            alarm = Timer(max(0.01, deadline-monotonic()), sat.interrupt)
            alarm.start()
            try:
                ans = sat.solve_limited(expect_interrupt=True)
            finally:
                alarm.cancel()
                alarm.join()
            if ans is None:
                break
            if not ans:
                proof = sat.get_proof() or []
                verdict, nproof = verify_unsat(proof, min(global_end+12, monotonic()+5))
                return verdict, rounds, cuts, nproof
            rounds += 1
            pos = {x for x in sat.get_model() if x > 0}
            def val(x):
                return (abs(x) in pos) == (x > 0)
            order = sorted(V, key=lambda i: sum(val(lt[j,i]) for j in V if j != i))
            assert all(val(lt[i,j]) for i,j in combinations(order, 2))
            mat = np.zeros((N,N), dtype=bool)
            for i,j in combinations(V, 2):
                mat[i,j] = mat[j,i] = val(red[order[i],order[j]])
            bad = np.ones(len(SIX), dtype=bool)
            for i,j in AP:
                bad &= ~mat[SIX[:,i], SIX[:,j]]
            if not bad.any():
                nr = nb = n = 0
                for a,b,c,d,e,f in combinations(V,6):
                    n += 1
                    nr += int(mat[a,b] and mat[b,c] and mat[c,d] and
                              mat[d,e] and mat[e,f] and mat[a,f])
                    nb += int(not (mat[a,f] or mat[b,f] or mat[b,e] or
                                   mat[c,e] or mat[c,d]))
                ranks = []
                for j in V:
                    ranks.append(1+max((ranks[i] for i in range(j) if mat[i,j]), default=0))
                assert (n,nr,nb) == (376740,0,0)
                assert ranks == [rank[i]+1 for i in order]
                masks = [sum(1 << j for j in range(i+1,N) if mat[i,j]) for i in V]
                return "SAT", {"sextuples": n, "red_MC6": nr, "blue_AP6": nb,
                               "ranks": ranks, "upper_red_row_masks_bit0_vertex1": masks}
            for row in SIX[bad]:
                t = [order[i] for i in row]
                # This cut is valid in every order: only the five comparisons
                # making this labelled sextuple increasing are its guards.
                c = clean([-lt[i,j] for i,j in zip(t,t[1:])] +
                          [red[t[i],t[j]] for i,j in AP])
                assert c is not None
                if c not in known:
                    known.add(c)
                    clauses.append(c)
                    sat.add_clause(c)
                    cuts += 1
    return "UNKNOWN", rounds, cuts

cases = []
for r in range(6):
    s = [5]*6
    s[r] = 3
    cases.append(tuple(s))
for p,q in combinations(range(6), 2):
    s = [5]*6
    s[p] = s[q] = 4
    cases.append(tuple(s))
print("feasible two-rank interleavings:",
      {(a,b):len(pair_orders(a,b)) for a,b in sorted({
          (s[p],s[q]) for s in cases for p,q in combinations(range(6),2)})},
      flush=True)
global_end = monotonic()+260
counts = Counter()
for idx,s in enumerate(cases):
    remaining = global_end-monotonic()
    if remaining <= 0:
        break
    result = run(s, monotonic()+min(40, remaining/(len(cases)-idx)))
    counts[result[0]] += 1
    print("".join(map(str,s)), result, flush=True)
    if result[0] == "SAT":
        break
print("summary:", dict(counts), "unstarted:", len(cases)-sum(counts.values()))
```
