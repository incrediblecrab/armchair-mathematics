```python
from itertools import combinations, product, pairwise, islice
from time import monotonic
from math import comb
import numpy as np
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

def experiment():
    start = monotonic()
    stop = start + 265
    groups = [(0,3,4), (7,8,9,10,12), (11,14,15), (13,16,17,18,19),
              (21,24,26), (20,22,23,25), (1,2,5,6)]
    cls = {v:k for k,g in enumerate(groups) for v in g}
    V = sorted(cls.keys() - {3,13,20})
    edges = list(combinations(V,2))
    eid = {uv:e for e,uv in enumerate(edges,1)}
    def edge(u,v):
        return eid[min(u,v),max(u,v)]
    seed = np.array([False] + [(cls[u]-cls[v])%7 in (0,1,6) for u,v in edges])
    # A positive red literal means that the initially blue edge is flipped.
    red = np.arange(277,dtype=np.int32)
    red[seed] *= -1
    pos = np.zeros((24,24),dtype=np.int16)
    for (i,j),e in zip(combinations(range(24),2), range(1,277)):
        pos[i,j] = pos[j,i] = e
    rank = (0,7,1,6,2,5,3,4)
    orders = (rank, tuple(7-k for k in rank))
    S = sorted(groups[1]+groups[2])
    P,Q = [{edge(S[a],S[b]) for a,b in pairwise(o)} for o in orders]
    branches = [(e,) for e in sorted(P&Q)] + list(product(sorted(P-Q),sorted(Q-P)))
    assert len(branches)==13

    hard = set()
    def clause(lits):
        return tuple(sorted(map(int,lits)))
    for e in P|Q:
        p,q = edges[e-1]
        for i,j in product(groups[6],groups[4]):
            assert i<p<q<j
            hard.add(clause(red[[edge(i,p),e,edge(q,j),edge(i,j)]]))
    cycle = np.array([(pos[a,b],pos[b,c],pos[c,d],pos[d,a])
                      for a,b,c,d in combinations(range(24),4)],dtype=np.int16)
    for row in red[cycle]:
        hard.add(clause(row))

    paths = np.empty((2,comb(24,8),7),dtype=np.int16)
    it = combinations(range(24),8)
    off = 0
    while batch := list(islice(it,8192)):
        X = np.array(batch)
        for h,o in enumerate(orders):
            Y = X[:,o]
            arr = pos[Y[:,:-1],Y[:,1:]]
            paths[h,off:off+len(X)] = arr
            for row in -red[arr[seed[arr].sum(axis=1)>=6]]:
                hard.add(clause(row))
        off += len(X)
    assert off==735471 and len(cycle)==10626
    assert [int(seed[A].all(axis=1).sum()) for A in paths]==[1,1]
    assert not (~seed[cycle]).all(axis=1).any()
    print("Initial exact witness clauses:",len(hard),flush=True)

    def verify(flips):
        changed = {edges[e-1] for e in flips}
        def isred(u,v):
            uv = (min(u,v),max(u,v))
            return (abs(cls[u]-cls[v]) in (0,1,6)) ^ (uv in changed)
        counts = [0,0,0]
        for T in combinations(V,8):
            for h,o in enumerate(orders):
                counts[h] += all(isred(T[a],T[b]) for a,b in pairwise(o))
        for a,b,c,d in combinations(V,4):
            counts[2] += not any((isred(a,b),isred(b,c),isred(c,d),isred(d,a)))
        assert counts == [0,0,0]
        print("SURVIVOR; original-label flips:",sorted(changed),
              "counts (ordinary, reflected, perimeter):",counts,flush=True)

    solvers = []
    for branch in branches:
        f = WCNF()
        for c in sorted(hard):
            f.append(c)
        for e in branch:
            f.append([e])
        for e in range(1,277):
            f.append([-e],weight=1)
        solvers.append(RC2(f,solver="g3",adapt=False,exhaust=False,trim=0,minz=False))
    unavailable = set()
    proven = 18
    cursor = 0
    try:
        while monotonic()<stop:
            lbs = [277 if k in unavailable else r.cost for k,r in enumerate(solvers)]
            if min(lbs)-1>proven:
                proven = min(lbs)-1
                print("EXCLUDED",proven,"seconds",round(monotonic()-start,1),flush=True)
            if len(unavailable)==13:
                break
            least = min(lbs)
            k = next((cursor+d)%13 for d in range(13) if lbs[(cursor+d)%13]==least)
            cursor = (k+1)%13
            r = solvers[k]
            r.oracle.conf_budget(1800)
            ans = r.oracle.solve_limited(assumptions=r.sels+r.sums)
            if ans is None:
                continue
            if ans is False:
                r.get_core()
                if not r.core:
                    unavailable.add(k)
                else:
                    # Each inconsistent soft core raises the certified cost bound.
                    r.process_core()
                continue
            flips = [x for x in r.oracle.get_model() if 1<=x<=276]
            assert set(branches[k])<=set(flips) and len(flips)==r.cost
            col = seed.copy()
            col[flips] = ~col[flips]
            assert not (~col[cycle]).all(axis=1).any()
            new = set()
            for A in paths:
                for s in range(0,len(A),32768):
                    a = A[s:s+32768]
                    for row in -red[a[col[a].all(axis=1)]]:
                        new.add(clause(row))
            if not new:
                verify(flips)
                return
            assert new.isdisjoint(hard)
            hard.update(new)
            for other in solvers:
                for c in sorted(new):
                    other.add_clause(list(c))
        lb = [277 if k in unavailable else r.cost for k,r in enumerate(solvers)]
        print("Largest fully excluded flip radius:",max(proven,min(lb)-1),
              "branch lower bounds:",lb,flush=True)
    finally:
        for r in solvers:
            r.delete()

experiment()
```
