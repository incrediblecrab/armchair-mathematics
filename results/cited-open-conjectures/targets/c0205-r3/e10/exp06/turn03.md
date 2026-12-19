```python
from itertools import combinations
from collections import Counter, defaultdict
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

G = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
E = sorted(tuple(sorted(e)) for e in G.edges())
V = tuple(range(18))
F = (1 << 18) - 1
def mask(it): return sum(1 << x for x in it)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
def v(i,j): return 1+18*i+j
L = [mask(j for j in V if i!=j and not set(E[i]).isdisjoint(E[j])) for i in V]
autos = [tuple(E.index(tuple(sorted((a[x],a[y])))) for x,y in E)
         for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
pairs = set(combinations(V,2))
reps = []
while pairs:
    p,q = (9,16) if (9,16) in pairs else min(pairs)
    orb = {tuple(sorted((a[p],a[q]))) for a in autos}
    reps.append((p,q,len(orb)))
    pairs -= orb

def run(p,q):
    C = F ^ (1<<p) ^ (1<<q)
    K = tuple(bits(C))
    B = [L[i]&C if C>>i & 1 else 0 for i in V]
    pool = IDPool(start_from=325)
    with Solver(name='g4') as s:
        def equal(xs,k):
            for cl in CardEnc.equals(lits=xs,bound=k,vpool=pool).clauses:
                s.add_clause(cl)
        def OR(xs):
            a = pool.id()
            s.add_clause([-a]+xs)
            for x in xs: s.add_clause([a,-x])
            return a
        inc = [[] for _ in V]
        for i,j in combinations(V,2):
            if L[i]>>j & 1:
                if i in K and j in K:
                    s.add_clause([v(i,j)])
                    s.add_clause([v(j,i)])
            else:
                xs = [v(i,j),v(j,i)] if i in K and j in K else [pool.id()]
                inc[i] += xs
                inc[j] += xs
        for xs in inc: equal(xs,1)
        high = [pool.id() for _ in V]
        s.add_clause([high[p]])  # global arc reversal
        for i in V:
            if i in K:
                nonadj = tuple(bits(C & ~B[i] & ~(1<<i)))
                out = [OR([v(i,j) for j in nonadj]),v(i,p),v(i,q)]
                inn = [OR([v(j,i) for j in nonadj]),v(p,i),v(q,i)]
            else:
                out = [v(i,j) for j in V if i!=j]
                inn = [v(j,i) for j in V if i!=j]
            need = 5-B[i].bit_count()
            equal(out+[-high[i]],need)
            equal(inn+[high[i]],need)

        # Enumerate both shores of every three-deletion cut with at most
        # one fixed crossing. Fixed arcs occur in opposite pairs.
        cuts = set()
        def cut(u,w,e):
            if min(u.bit_count(),w.bit_count()) >= 2:
                cuts.add((u,w,e))
        def unions(parts):
            a = [0]
            for t in parts: a.extend([x|t for x in a])
            return a
        host = nx.Graph()
        host.add_nodes_from(V)
        host.add_edges_from((i,j) for i in K for j in bits(B[i]) if i<j)
        for S in combinations(V,3):
            alive = F ^ mask(S)
            h = host.subgraph(bits(alive))
            parts = [mask(t) for t in nx.connected_components(h)]
            for u in unions(parts)[1:-1]:
                cut(u,alive^u,0)
            for i,j in nx.bridges(h):
                part = next(t for t in parts if t>>i & 1)
                f = seen = 1<<i
                while f:
                    t = 0
                    for x in bits(f):
                        t |= B[x] & ~(1<<j) if x==i else B[x]
                    f = t & part & ~seen
                    seen |= f
                assert not (seen>>j & 1)
                for ext in unions([t for t in parts if t!=part]):
                    u = seen|ext
                    cut(u,alive^u,v(i,j))
                    cut(alive^u,u,v(j,i))

        domain = defaultdict(list)
        stored = set()
        for u,w,e in sorted(cuts):
            cross = tuple(v(i,j) for i in bits(u) for j in bits(w & ~B[i]))
            if (e,cross) in stored: continue
            stored.add((e,cross))
            a = pool.id()
            if e:
                for x in cross: s.add_clause([-a,-x])
                domain[e].append(a)
            else:
                s.add_clause(list(cross))
                if len(cross)>1:
                    for cl in CardEnc.atmost(lits=list(cross),bound=1,vpool=pool).clauses:
                        s.add_clause([-a]+cl)
                for x in cross: domain[x].append(a)

        def stage(i,j):
            if i not in K or j not in K: return 3
            if B[i]>>j & 1: return 2
            return 0 if B[i].bit_count()==B[j].bit_count()==4 else 1
        results = []
        for k in range(4):
            for i in V:
                for j in V:
                    if i!=j and stage(i,j)==k:
                        e = v(i,j)
                        s.add_clause([-e,-high[i],high[j]]+domain[e])
            timer = Timer(7,s.interrupt)
            timer.start()
            try: ans = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                s.clear_interrupt()
            results.append(ans)
            if ans is False: break
        if results==[True]*4 or (len(results)==4 and results[-1] is True):
            model = {z for z in s.get_model() if z>0}
            rows = [mask(j for j in V if j!=i and v(i,j) in model) for i in V]
            print("CANDIDATE for independent audit",p,q,rows,flush=True)
        return tuple(results)

start = monotonic()
counts = Counter()
for idx,(p,q,w) in enumerate(reps):
    if monotonic()-start > 255:
        print("resume at index",idx)
        break
    ans = run(p,q)
    counts[str(ans)] += w
    print(idx,(p,q),"multiplicity",w,
          "strong plus critical: intact matching / all core matching / all core / all arcs",
          ans,flush=True)
print("labeled port pairs by stage outcomes",sorted(counts.items()),
      "elapsed",round(monotonic()-start,1))
```
