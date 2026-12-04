```python
from itertools import combinations, product, islice
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import ITotalizer
import numpy as np

N = 28
V = range(N)
P = (0, 8, 1, 7, 2, 6, 3, 5, 4)
Q = tuple(8-i for i in P)

def verify(blue):
    B = np.asarray(blue, dtype=np.bool_)
    counts = [0, 0, 0]
    seen = 0
    it = combinations(V, 9)
    while batch := list(islice(it, 16384)):
        s = np.asarray(batch, dtype=np.intp)
        seen += len(s)
        for h, order in enumerate((P, Q)):
            red = np.ones(len(s), dtype=np.bool_)
            for i, j in zip(order, order[1:]):
                red &= ~B[s[:, i], s[:, j]]
            counts[h] += int(np.count_nonzero(red))
    fours = 0
    for i, j, k, l in combinations(V, 4):
        fours += 1
        counts[2] += int(B[i,j] and B[j,k] and B[k,l] and B[i,l])
    print("EXHAUSTIVE", seen, fours, counts, flush=True)
    assert (seen, fours) == (comb(N,9), comb(N,4))
    assert counts == [0, 0, 0]

def search(t, seconds):
    start = monotonic()
    blocks, block = [], []
    for h, size in enumerate((7, t, 9-t, 5, 7)):
        blocks.append(tuple(range(len(block), len(block)+size)))
        block.extend([h]*size)
    assert len(block) == N
    top = 0
    cnf = []
    def new():
        nonlocal top
        top += 1
        return top
    def AND(a,b):
        z = new()
        cnf.extend(([-z,a], [-z,b], [z,-a,-b]))
        return z
    def OR(xs):
        if len(xs) == 1:
            return xs[0]
        z = new()
        cnf.append([-z, *xs])
        cnf.extend([z,-x] for x in xs)
        return z

    E = [[0]*N for _ in V]
    for i,j in combinations(V,2):
        if 1 <= block[j]-block[i] <= 2:
            E[i][j] = E[j][i] = new()
    nshort = top
    two = {}
    for i,k in combinations(V,2):
        if 2 <= block[k]-block[i] <= 3:
            two[i,k] = OR([AND(E[i][j], E[j][k]) for j in range(i+1,k)
                           if E[i][j] and E[j][k]])
    for i,l in combinations(V,2):
        if block[l]-block[i] >= 3:
            parts = [AND(two[i,k], E[k][l]) for k in range(i+1,l)
                     if (i,k) in two and 1 <= block[l]-block[k] <= 2]
            E[i][l] = E[l][i] = -OR(parts)

    # Propagate blue-chain obstructions directly, in addition to the gates.
    for A,B,C,D in combinations(blocks,4):
        for i,j,k,l in product(A,B,C,D):
            cnf.append([-E[i][j], -E[j][k], -E[k][l], -E[i][l]])

    # If j-k is blue, its blue neighbors in A on the left and D on
    # the right form a single red clique: every cross edge closes a chain.
    unary = {}
    def thresholds(v, S):
        nonlocal top
        key = (v, S)
        if key not in unary:
            xs = [E[v][u] for u in S]
            if len(xs) == 1:
                unary[key] = xs
            else:
                with ITotalizer(lits=xs, ubound=len(xs)-1, top_id=top) as g:
                    top = g.top_id
                    cnf.extend(g.cnf.clauses)
                    unary[key] = list(g.rhs)
        return unary[key]
    for A,B,C,D in combinations(blocks,4):
        if len(A)+len(D) < 9:
            continue
        for j,k in product(B,C):
            left, right = thresholds(j,A), thresholds(k,D)
            for s in range(max(1,9-len(D)), min(8,len(A))+1):
                cnf.append([-E[j][k], -left[s-1], -right[8-s]])

    seeds = set()
    for A,B in combinations(blocks,2):
        for s in combinations(A+B,9):
            for order in (P,Q):
                seq = tuple(s[r] for r in order)
                seeds.add(tuple(sorted(e for i,j in zip(seq,seq[1:])
                                       if (e := E[i][j]))))
    def inside(u,v):
        return range(min(u,v)+1, max(u,v))
    def room(u,v):
        return (min(u-1,blocks[block[v]][-1])-v if u>v
                else v-max(u+1,blocks[block[v]][0]))
    def seed(u,v,path):
        need = 8-len(path)
        if room(u,v) >= need:
            seeds.add(tuple(sorted(path)))
        elif len(path) < 3 and abs(u-v)-1 >= need:
            for w in inside(u,v):
                if E[v][w]:
                    seed(v,w,path+(E[v][w],))
    for i,j in combinations(V,2):
        if E[i][j]:
            seed(i,j,(E[i][j],))
            seed(j,i,(E[i][j],))
    assert () not in seeds
    cnf.extend(sorted(seeds))
    print("START", t, "short", nshort, "total_vars", top, "clauses", len(cnf),
          "path_seeds", len(seeds), flush=True)

    def cut(blue):
        length = [[0]*N for _ in V]
        for gap in range(1,N):
            for i in range(N-gap):
                j = i+gap
                if not blue[i][j]:
                    for u,v in ((i,j),(j,i)):
                        length[u][v] = max(2, 1+max((length[v][w] for w in inside(u,v)), default=0))
        cuts = set()
        def visit(u,v,path,quota):
            if not quota:
                return 0
            need = 8-len(path)
            if room(u,v) >= need:
                c = tuple(sorted(path))
                if c in cuts:
                    return 0
                cuts.add(c)
                return 1
            added = 0
            for w in inside(u,v):
                if E[v][w] and length[v][w] >= need+1:
                    added += visit(v,w,path+(E[v][w],),quota-added)
                    if added == quota:
                        break
            return added
        for u in V:
            for v in V:
                if length[u][v] >= 9:
                    visit(u,v,(E[u][v],),3)
        assert bool(cuts) == any(max(row)>=9 for row in length)
        return cuts

    models = added = 0
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        while monotonic()-start < seconds:
            solver.conf_budget(3000)
            ok = solver.solve_limited()
            if ok is None:
                continue
            if not ok:
                print("UNSAT", t, "models", models, "new_paths", added,
                      "conflicts", solver.accum_stats()["conflicts"], flush=True)
                return False
            models += 1
            m = set(solver.get_model())
            blue = [[bool(e and e in m) for e in row] for row in E]
            # Reconstruct the long colors without using any auxiliary variables.
            for i,l in combinations(V,2):
                if block[l]-block[i] >= 3:
                    chain = any(blue[i][j] and blue[j][k] and blue[k][l]
                                for j,k in combinations(range(i+1,l),2))
                    assert blue[i][l] == (not chain)
            cuts = cut(blue)
            if not cuts:
                print("CANDIDATE", t, "larger blue neighbors:", flush=True)
                for i in V:
                    print(i, [j for j in range(i+1,N) if blue[i][j]], flush=True)
                verify(blue)
                return True
            for c in sorted(cuts):
                solver.add_clause(c)
            added += len(cuts)
        print("UNKNOWN", t, "models", models, "new_paths", added,
              "conflicts", solver.accum_stats()["conflicts"], flush=True)
        return None

for t in range(1,9):
    if search(t, 30) is True:
        break
```
