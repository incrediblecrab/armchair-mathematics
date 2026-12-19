```python
from itertools import combinations, pairwise, product, islice
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import WCNF, IDPool
from pysat.examples.rc2 import RC2

def run():
    start = monotonic()
    groups = [(0,3,4), (7,8,9,10,12), (11,14,15), (13,16,17,18,19),
              (21,24,26), (20,22,23,25), (1,2,5,6)]
    cls = {u:k for k,g in enumerate(groups) for u in g}
    V = sorted(cls.keys() - {3,13,20})
    edges = list(combinations(V,2))
    E = np.zeros((24,24), dtype=int)
    seed = np.array([False] + [abs(cls[u]-cls[v]) in (0,1,6) for u,v in edges])
    red = np.arange(277)
    red[seed] *= -1
    for e,(i,j) in enumerate(combinations(range(24),2),1):
        E[i,j] = E[j,i] = e
    R = red[E].tolist()
    pool = IDPool(start_from=277)
    f = WCNF()

    order = (0,7,1,6,2,5,3,4)
    orders = (order,tuple(7-x for x in order))
    S = sorted(V.index(u) for u in groups[1]+groups[2])
    P,Q = [{int(E[S[i],S[j]]) for i,j in pairwise(o)} for o in orders]
    branches = [(e,) for e in sorted(P&Q)] + list(product(sorted(P-Q), sorted(Q-P)))
    assert len(branches)==13 and all(seed[e] for e in P|Q)
    # These two clauses encode precisely the union of the 13 branches.
    f.append(sorted(P))
    f.append(sorted(Q))
    for e in sorted(P|Q):
        p,q = (V.index(v) for v in edges[e-1])
        for i,j in product(groups[6],groups[4]):
            a,b = V.index(i),V.index(j)
            assert a<p<q<b
            f.append([R[a][p], R[p][q], R[q][b], R[b][a]])

    for i,j,k,l in combinations(range(24),4):
        f.append([R[i][j],R[j][k],R[k][l],R[l][i]])
    for i,j in combinations(range(24),2):
        # Common blue neighbors on opposite sides of chord ij close a perimeter.
        if j==i+1 or (i,j)==(0,23):
            continue
        side = pool.id()
        for k in range(24):
            if k not in (i,j):
                f.append([R[i][k],R[j][k], side if i<k<j else -side])

    # In cyclic order after i, its blue neighborhood has no increasing blue
    # two-edge path. Its sources and nonsources are red cliques of size <=7.
    for i in range(24):
        blue_nbr = [-R[i][j] for j in range(24) if j!=i]
        for c in CardEnc.atmost(blue_nbr,14,vpool=pool,encoding=EncType.seqcounter).clauses:
            f.append(c)

    # prev[i,j] means a nested traversal starts i,j. Each extension must
    # next use k strictly between i and j, so both orientations are covered.
    prev = {(i,j): R[i][j] for i in range(24) for j in range(24) if i!=j}
    for size in range(3,9):
        nxt = {}
        for i in range(24):
            for j in range(24):
                if abs(j-i)<size-1:
                    continue
                tail = [] if size==8 else [pool.id()]
                if tail:
                    nxt[i,j] = tail[0]
                for k in range(min(i,j)+1,max(i,j)):
                    if (j,k) in prev:
                        f.append([-R[i][j],-prev[j,k],*tail])
        prev = nxt

    it = combinations(range(24),8)
    while batch := list(islice(it,8192)):
        X = np.array(batch)
        for o in orders:
            T = X[:,o]
            A = E[T[:,:-1],T[:,1:]]
            for c in (-red[A[seed[A].sum(axis=1)>=6]]).tolist():
                f.append(c)
    for e in range(1,277):
        f.append([-e],weight=1)

    def verify(changes):
        flips = {edges[e-1] for e in changes}
        def isred(u,v):
            d = (cls[u]-cls[v])%7
            return (d in (6,0,1)) ^ (tuple(sorted((u,v))) in flips)
        counts = [0,0,0]
        totals = [0,0]
        for T in combinations(V,8):
            totals[0] += 1
            for h,o in enumerate(orders):
                counts[h] += all(isred(T[i],T[j]) for i,j in pairwise(o))
        for a,b,c,d in combinations(V,4):
            totals[1] += 1
            counts[2] += not any((isred(a,b),isred(b,c),isred(c,d),isred(d,a)))
        assert totals==[735471,10626] and counts==[0,0,0], (totals,counts)
        print("SURVIVOR; original-label flips",sorted(flips),"totals",totals,"counts",counts,flush=True)

    print("Combined 13-branch formula:",len(f.hard),"hard clauses;",f.nv,"variables",flush=True)
    proven = 25
    with RC2(f,solver="g3",adapt=False,trim=0,exhaust=False,minz=False) as r:
        while monotonic()-start<260:
            r.oracle.conf_budget(3000)
            ans = r.oracle.solve_limited(assumptions=r.sels+r.sums)
            if ans is None:
                continue
            if ans:
                flips = [v for v in r.oracle.get_model() if 1<=v<=276]
                assert len(flips)==r.cost and any(set(b)<=set(flips) for b in branches)
                verify(flips)
                return
            r.get_core()
            if not r.core:
                proven = 276
                break
            r.process_core()
            if r.cost-1>proven:
                proven = r.cost-1
                print("EXCLUDED",proven,"seconds",round(monotonic()-start,1),flush=True)
        print("Largest fully excluded flip radius:",proven,flush=True)
run()
```
