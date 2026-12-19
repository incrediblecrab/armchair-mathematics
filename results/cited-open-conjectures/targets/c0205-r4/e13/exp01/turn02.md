```python
from collections import Counter
from itertools import combinations
from time import monotonic

import networkx as nx
from pysat.formula import IDPool
from pysat.solvers import Solver

# Count literal covering pairs as well: the previous run excluded pairs
# extendible to a strongly 3-connected digraph, not raw degree-feasible marks.
types = {}
for m in range(1, 10):  # every nontrivial tree has at least two leaves
    for g in ([nx.empty_graph(1)] if m == 1 else nx.nonisomorphic_trees(m)):
        if m + sum(d == 1 for _, d in g.degree()) > 11:
            continue
        base = nx.bipartite.color(g)
        for flip in range(2):
            qv = sorted(v for v in g if base[v] == flip)
            pv = sorted(set(g) - set(qv))
            if max(len(qv), len(pv)) > 5:
                continue
            root = min(nx.center(g), key=lambda v: v not in qv)
            def sig(v, parent):
                return (int(v not in qv),
                        tuple(sorted(sig(w, v) for w in g[v] if w != parent)))
            edges = tuple((i, pv.index(w)) for i, v in enumerate(qv) for w in g[v])
            types.setdefault((len(qv), len(pv), sig(root, None)), edges)
catalog = [(a, b, e) for (a, b, _), e in sorted(types.items())]

def forests(q, p, c, start=0):
    if c == 0:
        if q == p == 0:
            yield ()
        return
    if max(q, p) > 5*c or q+p < c:
        return
    for i in range(start, len(catalog)):
        a, b, edges = catalog[i]
        if a <= q and b <= p:
            for rest in forests(q-a, p-b, c-1, i):
                yield catalog[i:i+1] + list(rest) if False else ((a,b,edges),) + rest

def build_edges(parts):
    qo = po = 0
    H = []
    for a,b,edges in parts:
        H.extend((qo+i, po+j) for i,j in edges)
        qo += a
        po += b
    return tuple(H)

def le(cnf, lits, k, prefix=()):
    if k < 0:
        cnf.append(list(prefix))
    elif k < len(lits):
        cnf.extend([*prefix, *(-v for v in s)] for s in combinations(lits,k+1))

def ge(cnf, lits, k, prefix=()):
    if k > len(lits):
        cnf.append(list(prefix))
    elif k > 0:
        cnf.extend([*prefix, *s] for s in combinations(lits,len(lits)-k+1))

def half(m, n, edges, ids, cnf, covers):
    A = {(i,j): ids.id() for i in range(m) for j in range(m) if i != j}
    ports = [ids.id() for _ in range(m)]
    le(cnf,ports,3)
    ge(cnf,ports,3)
    src = [0]*n
    edge_id = {}
    deg = [0]*m
    for e,(i,j) in enumerate(edges):
        src[j] |= 1<<i
        deg[i] += 1
        edge_id[i,j] = e
    for j in range(m):
        col = [A[i,j] for i in range(m) if i != j] + [ports[j]]
        le(cnf,col,3)
        ge(cnf,col,3)
        ge(cnf,[A[j,i] for i in range(m) if i != j],4-deg[j])
    # w_T implies EXACTLY 3 external neighbors overall. Requiring at least
    # one w_T for each edge suffices; no reverse implication is necessary.
    for T in range(1,1<<m):
        hit = [(j,s&T) for j,s in enumerate(src) if s&T]
        b = 3-len(hit)
        es = [edge_id[x.bit_length()-1,j] for j,x in hit if x&(x-1) == 0]
        if b < 0 or not es:
            continue
        inside = [i for i in range(m) if T>>i&1]
        outside = [i for i in range(m) if not T>>i&1]
        t = len(inside)
        if b > len(outside) or any(t-1+b+deg[i] < 4 for i in inside):
            continue
        if sum(max(0,4-deg[i]) for i in inside) > t*min(3,t-1)+b*min(3,t):
            continue
        w = ids.id()
        for e in es:
            covers[e].append(w)
        if b == 0:
            cnf.extend([-w,-A[i,j]] for i in inside for j in outside)
        else:
            ys = []
            for j in outside:
                y = ids.id()
                ys.append(y)
                incoming = [A[i,j] for i in inside]
                cnf.append([-y,*incoming])
                cnf.extend([-a,y] for a in incoming)
            le(cnf,ys,b,(-w,))
            ge(cnf,ys,b,(-w,))
    return A, ports

def replay(m, n, H, variables, positive):
    A, plits = variables
    arcs = {ij for ij,v in A.items() if v in positive}
    ports = {i for i,v in enumerate(plits) if v in positive}
    assert len(ports) == 3
    for i in range(m):
        assert sum(y==i for x,y in arcs) + (i in ports) == 3
        assert sum(x==i for x,y in arcs) + sum(x==i for x,y in H) >= 4
    marks = set()
    least_pure_boundary = 15
    for T in range(1,1<<m):
        ins = lambda i: (T>>i)&1
        outs = {j for i,j in arcs if ins(i) and not ins(j)}
        senders = [(e,j) for e,(i,j) in enumerate(H) if ins(i)]
        r = Counter(j for _,j in senders)
        outdeg = len(outs)+len(r)
        if outdeg == 3:
            marks.update(e for e,j in senders if r[j] == 1)
        incoming = {i for i,j in arcs if ins(j) and not ins(i)}
        indeg = len(incoming)+sum(ins(i) for i in ports)
        least_pure_boundary = min(least_pure_boundary,indeg,outdeg)
    return marks, least_pure_boundary

profiles = [(6,9,13,25),(6,9,12,227),(7,8,13,52),
            (7,8,12,354),(7,8,11,533)]
start = monotonic()
for p,q,h,expected in profiles:
    hs = [build_edges(parts) for parts in forests(q,p,15-h)]
    assert len(hs) == expected
    tally = Counter()
    unknown = []
    for idx,H in enumerate(hs):
        if monotonic()-start > 265:
            tally["unstarted"] = len(hs)-idx
            break
        assert len(H) == h == len(set(H))
        R = tuple((j,i) for i,j in H)
        ids, cnf, covers = IDPool(), [], [[] for _ in H]
        Q = half(q,p,H,ids,cnf,covers)
        P = half(p,q,R,ids,cnf,covers)
        if not all(covers):
            tally["no_individual_mark"] += 1
            continue
        with Solver(name="g4", bootstrap_with=cnf+covers) as solver:
            solver.conf_budget(12000)
            sat = solver.solve_limited()
            if sat is None:
                tally["unknown"] += 1
                unknown.append(idx)
            elif not sat:
                tally["unsat"] += 1
            else:
                model = {v for v in solver.get_model() if v>0}
                mq,bq = replay(q,p,H,Q,model)
                mp,bp = replay(p,q,R,P,model)
                assert mq|mp == set(range(h))
                # A pure boundary of size <=2 obstructs every port bijection.
                assert min(bq,bp) <= 2
                tally["raw_cover"] += 1
    print((p,q,3,h), "classes",len(hs),dict(tally),"undecided_ids",unknown,
          "seconds",round(monotonic()-start,1),flush=True)
    if "unstarted" in tally:
        break
```
