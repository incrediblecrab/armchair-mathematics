```python
from itertools import combinations, product
from time import monotonic
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

W = nx.Graph()
W.add_nodes_from(range(27))
def row(vs, ns):
    W.add_edges_from(product(vs, ns))
row([0,2], range(12,27))
row([1], [*range(7,20),24,26])
row([3,5,6], [*range(7,20),22,24,26])
row([4], [*range(12,25),26])
row([7], range(15,27))
row([8], [15,16,*range(18,27)])
row([9], [17,*range(19,27)])
row([10], range(18,27))
row([11], [15,*range(18,27)])
row(range(12,15), range(20,27))
row(range(15,20), [20,21,23,25])
assert len(W.edges) == 199
blue = W.has_edge

reps = [(7,1,15),(7,1,16),(7,1,17),(7,1,18),(7,1,19),
        (7,3,15),(7,3,16),(7,3,17),(7,3,18),(7,3,19),
        (7,20,15),(7,20,16),(7,20,18),(7,25,15),(7,25,16),(7,25,18),
        (8,1,15),(8,1,16),(8,1,18),(8,3,15),(8,3,16),(8,3,18),
        (8,20,15),(8,25,15),(9,1,15),(9,1,16),(9,1,17),(9,3,15),
        (9,3,16),(9,3,17),(9,20,15),(9,20,16),(9,25,15),(9,25,16),
        (10,1,16),(10,3,16)]

sole = []
adj = [set(W[v]) for v in W]
def sparse(s, avail, edge):
    if len(s) == 8:
        if edge is not None:
            sole.append((s, edge))
        return
    for i, v in enumerate(avail[:len(avail)-(8-len(s))+1] if len(avail)>=8-len(s) else []):
        h = adj[v].intersection(s)
        if not h:
            sparse(s+(v,),avail[i+1:],edge)
        elif edge is None and len(h)==1:
            sparse(s+(v,),avail[i+1:],(v,next(iter(h))))
sparse((),list(range(27)),None)
assert len(sole)==14

def bad_orders(order, limit=96):
    pos = {v:i for i,v in enumerate(order)}
    bad = set()
    for seq in (order, order[::-1]):
        def visit(t, lo, hi):
            k = 8-len(t)
            if not k:
                bad.add(tuple(sorted(t,key=pos.__getitem__)))
                return
            low = len(t)%2==0
            choices = range(lo,hi-k+2) if low else range(hi,lo+k-2,-1)
            for i in choices:
                if not t or not blue(t[-1],seq[i]):
                    visit(t+(seq[i],), i+1 if low else lo, hi if low else i-1)
                    if len(bad)>=limit:
                        return
        visit((),0,len(seq)-1)
        if len(bad)>=limit:
            break
    return bad

def certify(t, order):
    assert set(order)==set(W)-set(t) and len(order)==24
    paths = [[0,7,1,6,2,5,3,4], [7,0,6,1,5,2,4,3]]
    counts = [0,0,0]
    n8 = n4 = 0
    for s in combinations(order,8):
        n8 += 1
        for j,p in enumerate(paths):
            counts[j] += all(not blue(s[a],s[b]) for a,b in zip(p,p[1:]))
    for a,b,c,d in combinations(order,4):
        n4 += 1
        counts[2] += blue(a,b) and blue(b,c) and blue(c,d) and blue(d,a)
    print("INDEPENDENT CERTIFICATE",t,order,(n8,n4),counts,flush=True)
    assert (n8,n4)==(735471,10626) and counts==[0,0,0]

def test(t):
    V = sorted(set(W)-set(t))
    pool = IDPool()
    o = {}
    for a,b in combinations(V,2):
        o[a,b] = pool.id()
        o[b,a] = -o[a,b]
    with Solver(name='cadical195') as sol:
        add = sol.add_clause
        for a,b,c in combinations(V,3):
            add([-o[a,b],-o[b,c],o[a,c]])
            add([o[a,b],o[b,c],-o[a,c]])
        twins = {}
        for v in V:
            twins.setdefault(frozenset(adj[v].intersection(V)),[]).append(v)
        for g in twins.values():
            for a,b in zip(g,g[1:]):
                add([o[a,b]])
        singles = [g[0] for g in twins.values() if len(g)==1]
        if len(singles)>=2:
            add([o[singles[0],singles[-1]]])

        def block(s):
            add([-o[a,b] for a,b in zip(s,s[1:])])
        for a,b,c,d in combinations(V,4):
            for q in ((a,b,c,d),(a,b,d,c),(a,c,b,d)):
                if all(blue(q[i],q[(i+1)%4]) for i in range(4)):
                    for r in (q,q[::-1]):
                        for i in range(4):
                            block(r[i:]+r[:i])
        for s,(x,y) in sole:
            if set(s).isdisjoint(t):
                lits = [o[z,v] for z in s if z not in (x,y) for v in (x,y)]
                sol.append_formula(CardEnc.equals(lits=lits,bound=6,vpool=pool,
                                                  encoding=EncType.seqcounter).clauses)
        def model_order():
            positive = set(sol.get_model())
            return sorted(V,key=lambda a:sum(o[b,a] in positive for b in V if a!=b))

        sol.conf_budget(6000)
        res = sol.solve_limited()
        if res is False:
            return 'UNSAT-sparse',sol.accum_stats()['conflicts'],0
        cuts = 0
        if res is True:
            order = model_order()
            bad = bad_orders(order)
            if not bad:
                certify(t,order)
                return 'WITNESS',0,0
            for s in sorted(bad):
                block(s)
                block(s[::-1])
            cuts = len(bad)

        # L[x,y,k]: a nested red alternating path starting x,y has
        # at least k vertices. Both directions of each red edge are used.
        # If z is between x and y, prepend x to any path starting y,z.
        red = {y:[x for x in V if x!=y and not blue(x,y)] for y in V}
        L = {(x,y,k):pool.id() for y in V for x in red[y] for k in range(3,8)}
        for y in V:
            for x in red[y]:
                for z in red[y]:
                    if x==z:
                        continue
                    between = pool.id()
                    p,q = o[x,z],o[z,y]
                    add([-p,-q,between])
                    add([p,q,between])
                    add([-between,L[x,y,3]])
                    for k in range(3,7):
                        add([-between,-L[y,z,k],L[x,y,k+1]])
                    add([-between,-L[y,z,7]])
        sol.conf_budget(35000)
        res = sol.solve_limited()
        if res is True:
            certify(t,model_order())
        return ('WITNESS' if res is True else 'UNSAT-full' if res is False else 'UNKNOWN',
                sol.accum_stats()['conflicts'],cuts)

start = monotonic()
results = {}
for t in reps:
    if monotonic()-start > 260:
        break
    result = test(t)
    results[t] = result[0]
    print(t,*result,"elapsed",round(monotonic()-start,1),flush=True)
    if result[0]=='WITNESS':
        break
print("summary",Counter(results.values()),"unresolved",
      [t for t in reps if results.get(t) in (None,'UNKNOWN')],flush=True)
```
