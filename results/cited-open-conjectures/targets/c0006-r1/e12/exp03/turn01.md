```python
from itertools import combinations
from functools import lru_cache
from math import comb
from time import monotonic
import random
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
N = 31
V = range(N)
E = list(combinations(V, 2))
pool = IDPool()
R = {e: pool.id() for e in E}  # positive = red
cnf = []

# A red MC5 is two red increasing two-edge paths joined at their
# common middle vertex, together with the edge between the extremes.
two = {(i, j): pool.id() for i, j in E if j-i >= 2}
for a, b, c in combinations(V, 3):
    cnf.append([-R[a,b], -R[b,c], two[a,c]])
    if b-a >= 2 and c-b >= 2:
        cnf.append([-two[a,b], -two[b,c], -R[a,c]])

# F[t,i,j]: a forward prefix of t blue edges ends on ij.
# Q[t,i,j]: an inward suffix of t blue edges starts on ij,
# traversing j->i for even t and i->j for odd t.
def states(forward):
    tables = [None, {e: -r for e, r in R.items()}]
    parents = {}
    for t in range(2, 7):
        prev, cur = tables[-1], {}
        for i,j in E:
            if forward:
                cand = ([(k,j) for k in range(i)] if t%2 == 0 else
                        [(i,k) for k in range(j+1,N)])
            else:
                cand = ([(i,k) for k in range(i+1,j)] if t%2 == 0 else
                        [(k,j) for k in range(i+1,j)])
            keys = [e for e in cand if e in prev]
            if not keys:
                continue
            p = [prev[e] for e in keys]
            z = cur[i,j] = pool.id()
            parents[t,i,j] = keys
            cnf.extend([[-z, -R[i,j]], [-z, *p]])
            cnf.extend([[R[i,j], -u, z] for u in p])
        tables.append(cur)
    return tables, parents

F, fp = states(True)
Q, qp = states(False)

def matching(tab, forward):
    m = {e: pool.id() for e in tab[6]}
    for (i,j), v in m.items():
        cnf.append([-v, tab[6][i,j]])
        blockers = ([(i,h) for h in range(i+1,j)] if forward else
                    [(h,j) for h in range(i)])
        cnf.extend([[-v, R[e]] for e in blockers])
    marks = []
    for i in V:
        incident = [v for e,v in m.items() if i in e]
        if len(incident) > 1:
            cnf.extend(CardEnc.atmost(incident, 1, vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
        outgoing = [v for (u,_),v in m.items() if u == i]
        if outgoing:
            z = pool.id()
            cnf.append([-z, *outgoing])
            marks.append(z)
    cnf.extend(CardEnc.atleast(marks, 5, vpool=pool,
                               encoding=EncType.seqcounter).clauses)
    return m

MF, MQ = matching(F, True), matching(Q, False)
print("initial relaxation: variables", pool.top, "clauses", len(cnf), flush=True)

# Each join is a class of actual AP8 copies. Cutting a violated join
# is valid because the prefix and suffix occupy strictly nested intervals.
joins = []
for t in (3, 6, 1):
    for (i,j), u in F[t].items():
        for k in range(i+1,j):
            e = (i,k) if t%2 == 0 else (k,j)
            v = Q[7-t].get(e)
            if v is not None:
                joins.append((t,(i,j),e,u,v))

def ap8_count(red):
    b = np.triu(1-red, 1)
    p = b
    for t in range(2,8):
        if t%2 == 0:
            s = p.cumsum(axis=0)
        else:
            s = p[:,::-1].cumsum(axis=1)[:,::-1]
        p = b*(s-p)
    return int(p.sum())

def ordered_ap(vertices):
    return [vertices[h//2 if h%2 == 0 else -(h//2)-1]
            for h in range(len(vertices))]

def edge(a,b):
    return (a,b) if a < b else (b,a)

def bits(red):
    return ''.join(str(int(red[e])) for e in E)

# Phase suggestions only: these never become permanent restrictions.
# Such a guide is red-MC5-free: a cycle would need one vertex per
# block, nondecreasing labels through the five blocks, and a strict
# decrease in the opposite direction at closure.
rng = random.Random(58131)
ei, ej = np.triu_indices(N,1)
def phase_guide(seconds):
    end = monotonic()+seconds
    best, bestred = 10**9, None
    while monotonic() < end and best:
        h = rng.choice([3,4,5,6,7])
        sizes = [h,7,7,7,10-h]
        groups = np.repeat(np.arange(5), sizes)
        a,b = groups[ei],groups[ej]
        levels = rng.choice([3,4,5])
        x = np.concatenate([np.sort(rng.choices(range(levels),k=n))
                            [::(-1 if k in (0,4) else 1)]
                            for k,n in enumerate(sizes)])
        def paint():
            r = np.zeros((N,N), dtype=np.int64)
            r[ei,ej] = np.where(a==b, False,
                         np.where(b==a+1, x[ei]<=x[ej],
                         np.where((a==0)&(b==4), x[ej]<x[ei], True)))
            return r
        r = paint()
        score = ap8_count(r)
        for it in range(130):
            if score < best:
                best, bestred = score, r.copy()
            if not best:
                break
            u = rng.randrange(N)
            old, x[u] = x[u], rng.randrange(levels)
            r1 = paint()
            c = ap8_count(r1)
            if c <= score or (it < 55 and rng.randrange(25)==0):
                r, score = r1, c
            else:
                x[u] = old
    print("phase guide: red MC5=0, blue AP8=", best, flush=True)
    return best, bestred

def verify(red):
    A = red.tolist()
    nr = sum(A[a][b] and A[b][c] and A[c][d] and A[d][e] and A[a][e]
             for a,b,c,d,e in combinations(V,5))
    nb = sum(not (A[a][h] or A[b][h] or A[b][g] or A[c][g] or
                  A[c][f] or A[d][f] or A[d][e])
             for a,b,c,d,e,f,g,h in combinations(V,8))
    print("independent exhaustive counts: red", nr, "/", comb(N,5),
          "blue", nb, "/", comb(N,8), flush=True)
    return nr, nb

with Solver(name="g4", bootstrap_with=cnf) as sat:
    models = literal_cuts = join_cuts = 0
    best = None
    bestbits = bestmatch = None
    pin = []
    while monotonic()-start < 267:
        sat.conf_budget(1800)
        ans = sat.solve_limited(assumptions=pin)
        if ans is None:
            continue
        if not ans:
            print("UNSAT", "under guide pins only" if pin else
                  "unrestricted; needs independent proof replay", flush=True)
            if pin:
                pin = []
                continue
            break
        model = set(sat.get_model())
        red = np.zeros((N,N),dtype=np.int64)
        red[ei,ej] = [R[e] in model for e in E]
        nblue = ap8_count(red)
        models += 1

        @lru_cache(None)
        def witness(f,t,i,j):
            if t == 1:
                return (i,j)
            tab, par = (F,fp) if f else (Q,qp)
            e = next(e for e in par[t,i,j] if tab[t-1][e] in model)
            w = witness(f,t-1,*e)
            if f:
                return w + ((i if t%2==0 else j),)
            return ((j if t%2==0 else i),) + w

        match = []
        for f, m in [(True,MF),(False,MQ)]:
            selected = [e for e,v in m.items() if v in model][:5]
            assert len({i for e in selected for i in e}) == 10
            paths = []
            for i,j in selected:
                w = witness(f,6,i,j)
                expected = ordered_ap(sorted(w,reverse=not f))
                assert list(w)==expected and all(not red[edge(a,b)]
                                                 for a,b in zip(w,w[1:]))
                assert (w[-2:]==(j,i) and all(red[i,h] for h in range(i+1,j))
                        if f else
                        w[:2]==(j,i) and all(red[h,j] for h in range(i)))
                paths.append(tuple(a+1 for a in w))
            match.append(paths)

        if best is None or nblue < best:
            best, bestbits, bestmatch = nblue, bits(red), match
            print("model", models, "blue AP8", nblue, "elapsed",
                  round(monotonic()-start,1), flush=True)
        if not nblue:
            print("31-vertex colouring, lexicographic pairs, 1=red:", bits(red))
            print("forward witnesses; reverse witnesses:", match)
            assert verify(red)==(0,0)
            break

        concrete = set()
        hit = 0
        for t,e,g,u,v in joins:
            if u not in model or v not in model:
                continue
            hit += 1
            if len(concrete)<256:
                w = witness(True,t,*e) + witness(False,7-t,*g)[1:]
                assert len(set(w))==8 and list(w)==ordered_ap(sorted(w))
                clause = tuple(R[edge(a,b)] for a,b in zip(w,w[1:]))
                assert all(-z in model for z in clause)
                concrete.add(clause)
            sat.add_clause([-u,-v])
        assert hit and concrete
        for clause in sorted(concrete):
            sat.add_clause(clause)
        literal_cuts += len(concrete)
        join_cuts += hit
        if models == 1:
            score, guide = phase_guide(8)
            phases = [v if guide[e] else -v for e,v in R.items()]
            sat.set_phases(phases)
            if score == 0:
                pin = phases

    print("models", models, "literal copy cuts", literal_cuts,
          "join cuts", join_cuts, "solver stats", sat.accum_stats())
    if best is not None and best != 0:
        print("best relaxation model: red MC5=0, blue AP8=", best)
        print("lexicographic edge bits:", bestbits)
        print("forward witnesses; reverse witnesses:", bestmatch)
```
