```python
from itertools import combinations
from collections import Counter, defaultdict
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

G = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
E = sorted(tuple(sorted(e)) for e in G.edges())
V = tuple(range(18))
def adj(i,j): return i != j and not set(E[i]).isdisjoint(E[j])
def var(i,j): return 1 + 18*i + j
def elems(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
def mask(it): return sum(1 << x for x in it)
def subsets(parts):
    a = [0]
    for part in parts: a += [x | part for x in a]
    return a

def test(p,q,limit):
    C = tuple(i for i in V if i not in (p,q))
    fixed = {(i,j) for i in C for j in C if adj(i,j)}
    L = [mask(j for j in V if (i,j) in fixed) for i in V]
    pool = IDPool(start_from=325)
    s = Solver(name='g4')
    def card(lits,bound,eq=False):
        fn = CardEnc.equals if eq else CardEnc.atmost
        return fn(lits=lits,bound=bound,vpool=pool).clauses
    def add(cs):
        for cl in cs: s.add_clause(cl)
    def either(xs):
        a = pool.id()
        s.add_clause([-a]+xs)
        for x in xs: s.add_clause([a,-x])
        return a
    def solve(seconds):
        timer = Timer(seconds,s.interrupt)
        timer.start()
        try: return s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
    for i,j in fixed: s.add_clause([var(i,j)])
    inc = [[] for _ in V]
    for i,j in combinations(V,2):
        if adj(i,j): continue
        xs = [var(i,j),var(j,i)] if i in C and j in C else [pool.id()]
        inc[i] += xs
        inc[j] += xs
    for xs in inc: add(card(xs,1,True))
    high = [pool.id() for _ in V]
    for i in V:
        if i in C:
            mo = either([var(i,j) for j in C if j!=i and not adj(i,j)])
            mi = either([var(j,i) for j in C if j!=i and not adj(i,j)])
            out = [mo,var(i,p),var(i,q)]
            inn = [mi,var(p,i),var(q,i)]
        else:
            out = [var(i,j) for j in V if i!=j]
            inn = [var(j,i) for j in V if i!=j]
        need = 5-L[i].bit_count()
        add(card(out+[-high[i]],need,True))
        add(card(inn+[high[i]],need,True))

    def cut_layer(vertices,d,full):
        domain = defaultdict(set)
        cache = {}
        def record(u,w,e):
            small = min(u.bit_count(),w.bit_count()) == 1
            if full and small: return  # degrees handle both connectivity and light arcs here
            cross = tuple(var(i,j) for i in elems(u) for j in elems(w) if (i,j) not in fixed)
            key = (e,cross)
            if key in cache: return
            a = pool.id()
            cache[key] = a
            if e:
                for x in cross: s.add_clause([-a,-x])
                domain[e].add(a)
            else:
                if full: s.add_clause(list(cross))
                if not cross: return
                if len(cross)>1:
                    for cl in card(list(cross),1): s.add_clause([-a]+cl)
                for x in cross: domain[x].add(a)
        base = nx.Graph()
        base.add_nodes_from(vertices)
        base.add_edges_from(fixed)
        for S in combinations(vertices,d):
            h = base.subgraph(set(vertices)-set(S))
            parts = [mask(t) for t in nx.connected_components(h)]
            allv = sum(parts)
            for u in subsets(parts)[1:-1]: record(u,allv^u,0)
            for i,j in nx.bridges(h):
                part = next(t for t in parts if t>>i & 1)
                todo = 1<<i
                seen = todo
                while todo:
                    f = 0
                    for x in elems(todo):
                        f |= L[x] & ~(1<<j) if x==i else L[x]
                    todo = f & part & ~seen
                    seen |= todo
                assert not (seen>>j & 1)
                for ext in subsets([t for t in parts if t!=part]):
                    u = ext | seen
                    record(u,allv^u,var(i,j))
                    record(allv^u,u,var(j,i))
        return domain

    def rows():
        model = {x for x in s.get_model() if x>0}
        return [mask(j for j in V if j!=i and var(i,j) in model) for i in V]
    def audit(r,check_full):
        D = nx.DiGraph()
        D.add_nodes_from(V)
        D.add_edges_from((i,j) for i in V for j in elems(r[i]))
        assert all(sorted((D.in_degree(i),D.out_degree(i)))==[4,5] for i in V)
        H = D.subgraph(C).copy()
        hist = Counter()
        for x,y in list(H.edges()):
            H.remove_edge(x,y)
            b = nx.algorithms.connectivity.local_node_connectivity(H,x,y)
            H.add_edge(x,y)
            direct = sum(D.has_edge(x,z) and D.has_edge(z,y) for z in (p,q))
            hist[b,direct] += 1
            assert b+direct < 4
        print("sample rows",r,"(b,r) histogram",sorted(hist.items()),flush=True)
        if not check_full: return
        missing = set(D.edges())
        cert = {}
        checked = 0
        for d in range(4):
            for S in combinations(V,d):
                live = set(V)-set(S)
                hc = H.subgraph(live)
                dag = nx.condensation(hc)
                ix = dag.graph['mapping'].copy()
                for z in (p,q):
                    if z in live:
                        ix[z] = 18+z
                        dag.add_node(ix[z])
                for i,j in D.edges():
                    if i in live and j in live and (i not in C or j not in C):
                        dag.add_edge(ix[i],ix[j])
                assert nx.is_strongly_connected(dag)
                checked += 1
                alive = mask(live)
                for i,j in list(missing):
                    if i not in live or j not in live: continue
                    f = seen = 1<<i
                    while f and not (seen>>j & 1):
                        t = 0
                        for x in elems(f): t |= r[x] & ~(1<<j) if x==i else r[x]
                        f = t & alive & ~seen
                        seen |= f
                    if not (seen>>j & 1):
                        cert[i,j] = (S,seen)
                        missing.remove((i,j))
        assert checked==988 and not missing
        print("HIT",p,q,r,"deletions",checked,"sole-crossing (S,U mask)",sorted(cert.items()),flush=True)

    try:
        # If a specified set of ports supplies direct bypasses, Menger requires
        # a correspondingly smaller separator in the selected oriented core.
        for nports in range(3):
            domain = cut_layer(C,3-nports,False)
            for i in C:
                for j in C:
                    if i==j: continue
                    e = var(i,j)
                    for zs in combinations((p,q),nports):
                        cond = [-v for z in zs for v in (var(i,z),var(z,j))]
                        s.add_clause([-e]+cond+sorted(domain[e]))
            if nports==0 or nports==2:
                ans = solve(limit)
                print((p,q),"core bypass layer",nports,"SAT",ans,
                      "vars",s.nof_vars(),"clauses",s.nof_clauses(),flush=True)
                if ans is False: return False
                if ans and nports==2: audit(rows(),False)
        domain = cut_layer(V,3,True)
        for i in V:
            for j in V:
                if i!=j:
                    s.add_clause([-var(i,j),-high[i],high[j]]+sorted(domain[var(i,j)]))
        ans = solve(limit)
        print((p,q),"all simultaneous criticality and connectivity cuts",ans,
              "vars",s.nof_vars(),"clauses",s.nof_clauses(),flush=True)
        if ans: audit(rows(),True)
        return ans
    finally:
        s.delete()

start = monotonic()
for p,q in [(9,16),(0,3),(0,1),(4,15),(10,13)]:
    if monotonic()-start > 185: break
    if test(p,q,16) is True: break
print("elapsed",round(monotonic()-start,2))
```
