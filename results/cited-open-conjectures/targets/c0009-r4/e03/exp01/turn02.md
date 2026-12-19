```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

start = monotonic()
V = set(range(1,13))
def forced_path(order, allowed):
    @lru_cache(None)
    def length(i,j,side):
        if frozenset((order[i],order[j])) in allowed:
            return 0
        return 1 + max((length(k,j,1) if side==0 else length(i,k,0)
                        for k in range(i+1,j)), default=0)
    return any(length(i,j,s)>=6 for i,j in combinations(range(len(order)),2)
               for s in (0,1))

cores = []
for ss in combinations(range(1,13),6):
    S = set(ss)
    if any(2*sum(s<=k for s in S)<k for k in range(1,13)):
        continue
    T = V-S
    allowed = {frozenset((0,i)) for i in V} | {
        frozenset((s,t)) for s in S for t in T if s<t}
    for c in range(13):
        order = tuple(range(c,13))+tuple(range(c))
        if forced_path(order,allowed):
            continue
        gaps = {}
        for g in range(14):
            ext = order[:g]+(13,)+order[g:]
            vi = ext.index(0)
            cyc = ext[vi+1:]+ext[:vi]
            xi = cyc.index(13)
            for side in (cyc[:xi],cyc[xi+1:]):
                side = set(side)
                if side&S and side&T and not forced_path(ext,allowed|{
                        frozenset((13,i)) for i in side}):
                    assert g not in gaps
                    gaps[g] = side
        cores.append((ss,c,order,allowed,gaps))
assert len(cores)==60

@lru_cache(None)
def instance(n):
    pool = IDPool()
    E = {(a,b):pool.id(('b',a,b)) for a,b in combinations(range(n),2)}
    solver = Solver(name='cadical195')
    add = solver.add_clause
    for a,b,c,d in combinations(range(n),4):
        add([-E[a,b],-E[b,c],-E[c,d],-E[a,d]])
    # L(i,j,q,s): a nested red path of q edges starts on this edge,
    # from its smaller endpoint when s=0 and its larger endpoint when s=1.
    def L(i,j,q,s):
        return -E[i,j] if q==1 else pool.id(('l',i,j,q,s))
    for q in range(2,7):
        for i,j in combinations(range(n),2):
            if j-i<q: continue
            for s in (0,1):
                tail = [] if q==6 else [L(i,j,q,s)]
                for k in range(i+1,j):
                    u,w = (k,j) if s==0 else (i,k)
                    if w-u>=q-1:
                        add([E[i,j],-L(u,w,q-1,1-s)]+tail)
    for i in range(n):
        lits = [x for e,x in E.items() if i in e]
        if len(lits)>12:
            solver.append_formula(CardEnc.atmost(lits,12,vpool=pool,
                                    encoding=EncType.seqcounter).clauses)
    if n==21:
        solver.append_formula(CardEnc.atleast(list(E.values()),120,vpool=pool,
                                     encoding=EncType.cardnetwrk).clauses)
    return E,solver

def assumptions(core,gs,E):
    ss,c,order,allowed,gaps = core
    layout = []
    for g in range(14):
        layout += [13+i for i,h in enumerate(gs) if g==h]
        if g<13: layout.append(order[g])
    lits = []
    for (i,j),var in E.items():
        a,b = sorted((layout[i],layout[j]))
        if b<13:
            if a==0: lits.append(var)
            elif frozenset((a,b)) not in allowed: lits.append(-var)
        elif a<13 and a not in gaps[gs[b-13]]:
            lits.append(-var)
    return lits

# Reflection pairs: the cyclic neighbor list reverses and S,T exchange.
def key(core):
    ss,c,o,_,_ = core
    w = tuple(i in ss for i in range(1,13))
    r = tuple(not v for v in reversed(w))
    return min((w,o.index(0)),(r,12-o.index(0)))
seen = set()
reps = []
for core in cores:
    k = key(core)
    if k not in seen:
        seen.add(k)
        reps.append(core)
mult = Counter(map(key,cores))
print('skeletons, reflection representatives:', len(cores),len(reps),flush=True)
previous = [{()} for _ in reps]
for m in range(1,9):
    E,solver = instance(13+m)
    nxt = []
    tried = solved = weighted = 0
    for core,old in zip(reps,previous):
        good = set()
        for gs in combinations_with_replacement(sorted(core[4]),m):
            if not all(gs[:j]+gs[j+1:] in old for j in range(m)
                       if not j or gs[j]!=gs[j-1]):
                continue
            if monotonic()-start>265:
                print('partial level',m,'completed reps',len(nxt),
                      'tested',tried,'feasible',solved,flush=True)
                raise SystemExit
            tried += 1
            solver.conf_budget(25000)
            res = solver.solve_limited(assumptions=assumptions(core,gs,E))
            if res is None:
                # An undecided case must remain in the search.
                print('UNDECIDED retained',m,core[:2],gs,flush=True)
            if res is not False:
                good.add(gs)
                solved += 1
                weighted += mult[key(core)]
                if m==8 and res is True:
                    model = set(solver.get_model())
                    blue = {e for e,x in E.items() if x in model}
                    def count(p):
                        return sum(all(tuple(sorted((q[a],q[b]))) not in blue
                                       for a,b in zip(p,p[1:]))
                                   for q in combinations(range(21),7))
                    p=(0,6,1,5,2,4,3)
                    counts=(count(p),count(tuple(6-i for i in p)),
                            sum(all(e in blue for e in ((a,b),(b,c),(c,d),(a,d)))
                                for a,b,c,d in combinations(range(21),4)))
                    print('WITNESS',counts,sorted(blue),flush=True)
                    assert counts==(0,0,0)
                    raise SystemExit
        nxt.append(good)
    print('outside vertices',m,'SAT queries',tried,'retained',solved,
          'retained before reflection reduction',weighted,'live reps',
          sum(bool(g) for g in nxt),'seconds',round(monotonic()-start,1),flush=True)
    if not solved: break
    previous=nxt
```
