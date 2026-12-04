```python
from itertools import combinations, product, islice
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import ITotalizer
import numpy as np

def finish_t5():
    start = monotonic()
    V = range(28)
    blocks = (tuple(range(7)), tuple(range(7,12)), tuple(range(12,16)),
              tuple(range(16,21)), tuple(range(21,28)))
    block = [h for h,S in enumerate(blocks) for _ in S]
    P = (0,8,1,7,2,6,3,5,4)
    orders = (P, tuple(8-i for i in P))
    cnf, top = [], 0

    def new():
        nonlocal top
        top += 1
        return top

    def conj(x,y):
        z = new()
        cnf.extend(([-z,x], [-z,y], [z,-x,-y]))
        return z

    def disj(xs):
        assert xs
        if len(xs) == 1:
            return xs[0]
        z = new()
        cnf.append([-z,*xs])
        cnf.extend([z,-x] for x in xs)
        return z

    E = [[0]*28 for _ in V]
    for i,j in combinations(V,2):
        if 1 <= block[j]-block[i] <= 2:
            E[i][j] = E[j][i] = new()
    nshort = top
    two = {}
    for i,k in combinations(V,2):
        if 2 <= block[k]-block[i] <= 3:
            two[i,k] = disj([conj(E[i][j],E[j][k]) for j in range(i+1,k)
                             if E[i][j] and E[j][k]])
    for i,l in combinations(V,2):
        if block[l]-block[i] >= 3:
            E[i][l] = E[l][i] = -disj([
                conj(two[i,k],E[k][l]) for k in range(i+1,l)
                if (i,k) in two and 1 <= block[l]-block[k] <= 2])

    for A,B,C,D in combinations(blocks,4):
        for i,j,k,l in product(A,B,C,D):
            cnf.append([-E[i][j],-E[j][k],-E[k][l],-E[i][l]])

    unary = {}
    def thresholds(v,S):
        nonlocal top
        if (v,S) not in unary:
            xs = [E[v][u] for u in S]
            with ITotalizer(lits=xs, ubound=len(xs)-1, top_id=top) as g:
                top = g.top_id
                cnf.extend(g.cnf.clauses)
                unary[v,S] = list(g.rhs)
        return unary[v,S]

    for A,B,C,D in combinations(blocks,4):
        if len(A)+len(D) >= 9:
            for j,k in product(B,C):
                left,right = thresholds(j,A),thresholds(k,D)
                for s in range(max(1,9-len(D)),min(8,len(A))+1):
                    cnf.append([-E[j][k],-left[s-1],-right[8-s]])

    def inside(u,v):
        return range(min(u,v)+1,max(u,v))

    def room(u,v):
        S = blocks[block[v]]
        return min(u-1,S[-1])-v if u>v else v-max(u+1,S[0])

    seeds = set()
    for A,B in combinations(blocks,2):
        for s in combinations(A+B,9):
            for order in orders:
                seq = tuple(s[r] for r in order)
                seeds.add(tuple(sorted(e for i,j in zip(seq,seq[1:])
                                       if (e := E[i][j]))))

    def seed(u,v,path):
        need = 8-len(path)
        if room(u,v) >= need:
            seeds.add(tuple(sorted(path)))
        elif len(path)<3 and abs(u-v)-1 >= need:
            for w in inside(u,v):
                if E[v][w]:
                    seed(v,w,path+(E[v][w],))

    for i,j in combinations(V,2):
        if E[i][j]:
            seed(i,j,(E[i][j],))
            seed(j,i,(E[i][j],))
    assert () not in seeds
    cnf.extend(sorted(seeds))
    print("START t=5", nshort, top, len(cnf), len(seeds), flush=True)
    assert (nshort,top,len(cnf),len(seeds)) == (191,2683,18575,5192)

    def cut(blue):
        length = [[0]*28 for _ in V]
        for gap in range(1,28):
            for i in range(28-gap):
                j = i+gap
                if not blue[i][j]:
                    for u,v in ((i,j),(j,i)):
                        length[u][v] = max(2,1+max(
                            (length[v][w] for w in inside(u,v)),default=0))
        cuts = set()
        def visit(u,v,path,quota):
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
    with Solver(name="cadical195",bootstrap_with=cnf) as solver:
        while monotonic()-start < 250:
            solver.conf_budget(3000)
            ok = solver.solve_limited()
            if ok is None:
                continue
            if not ok:
                print("UNSAT t=5", "models",models,"new_paths",added,
                      "conflicts",solver.accum_stats()["conflicts"],flush=True)
                return
            models += 1
            m = set(solver.get_model())
            blue = [[bool(e and e in m) for e in row] for row in E]
            for i,l in combinations(V,2):
                if block[l]-block[i] >= 3:
                    chain = any(blue[i][j] and blue[j][k] and blue[k][l]
                                for j,k in combinations(range(i+1,l),2))
                    assert blue[i][l] == (not chain)
            cuts = cut(blue)
            if cuts:
                for c in sorted(cuts):
                    solver.add_clause(c)
                added += len(cuts)
                continue

            rows = [[j for j in range(i+1,28) if blue[i][j]] for i in V]
            print("CANDIDATE t=5 larger blue neighbors",rows,flush=True)
            M = np.zeros((28,28),dtype=np.bool_)
            for i,row in enumerate(rows):
                for j in row:
                    M[i,j] = M[j,i] = True
            hits = [0,0,0]
            seen9 = seen4 = 0
            it = combinations(V,9)
            while batch := list(islice(it,16384)):
                s = np.asarray(batch,dtype=np.intp)
                seen9 += len(s)
                for h,order in enumerate(orders):
                    red = np.ones(len(s),dtype=np.bool_)
                    for x,y in zip(order,order[1:]):
                        red &= ~M[s[:,x],s[:,y]]
                    hits[h] += int(np.count_nonzero(red))
            for i,j,k,l in combinations(V,4):
                seen4 += 1
                hits[2] += int(M[i,j] and M[j,k] and M[k,l] and M[i,l])
            print("EXHAUSTIVE",seen9,seen4,hits,flush=True)
            assert (seen9,seen4) == (comb(28,9),comb(28,4))
            assert hits == [0,0,0]
            return
        print("UNKNOWN t=5", "models",models,"new_paths",added,
              "conflicts",solver.accum_stats()["conflicts"],flush=True)

finish_t5()
```
