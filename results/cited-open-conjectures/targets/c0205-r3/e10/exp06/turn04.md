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
assert len(reps)==49 and sum(w for p,q,w in reps)==153

def unions(parts):
    a = [0]
    for t in parts: a += [x|t for x in a]
    return a

def test(p,q):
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
        def solve(seconds):
            timer = Timer(seconds,s.interrupt)
            timer.start()
            try: return s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                s.clear_interrupt()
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
        high = [pool.id() for i in V]
        s.add_clause([high[p]])
        for i in V:
            if i in K:
                nonadj = tuple(bits(C & ~B[i] & ~(1<<i)))
                out = [OR([v(i,j) for j in nonadj]),v(i,p),v(i,q)]
                inn = [OR([v(j,i) for j in nonadj]),v(p,i),v(q,i)]
            else:
                out = [v(i,j) for j in V if j!=i]
                inn = [v(j,i) for j in V if j!=i]
            equal(out+[-high[i]],5-B[i].bit_count())
            equal(inn+[high[i]],5-B[i].bit_count())

        host = nx.Graph()
        host.add_nodes_from(V)
        host.add_edges_from((i,j) for i in K for j in bits(B[i]) if i<j)
        cuts0 = set()
        cuts1 = defaultdict(set)
        for S in combinations(V,3):
            alive = F ^ mask(S)
            h = host.subgraph(bits(alive))
            parts = [mask(t) for t in nx.connected_components(h)]
            for u in unions(parts)[1:-1]:
                w = alive^u
                if min(u.bit_count(),w.bit_count()) >= 2:
                    cuts0.add((u,w))
            for i,j in nx.bridges(h):
                part = next(t for t in parts if t>>i & 1)
                seen = f = 1<<i
                while f:
                    t = 0
                    for x in bits(f):
                        t |= B[x] & ~(1<<j) if x==i else B[x]
                    f = t & part & ~seen
                    seen |= f
                assert not (seen>>j & 1)
                for ext in unions([t for t in parts if t!=part]):
                    u = seen|ext
                    w = alive^u
                    if min(u.bit_count(),w.bit_count()) >= 2:
                        cuts1[i,j].add((u,w))
                        cuts1[j,i].add((w,u))

        def cross(u,w):
            return tuple(v(i,j) for i in bits(u) for j in bits(w & ~B[i]))
        zero = {cross(u,w) for u,w in cuts0}
        for xs in sorted(zero): s.add_clause(list(xs))
        for i in K:
            for j in bits(B[i]):
                dom = []
                for xs in sorted({cross(u,w) for u,w in cuts1[i,j]}):
                    a = pool.id()
                    dom.append(a)
                    for x in xs: s.add_clause([-a,-x])
                s.add_clause([-high[i],high[j]]+dom)

        # First isolate the obstruction from fixed line-graph arcs alone.
        fixed = solve(1.5)
        if fixed is False: return fixed,False
        if fixed and (p,q)==(9,16):
            m = {x for x in s.get_model() if x>0}
            print("fixed-critical sample",p,q,[mask(j for j in V if j!=i and v(i,j) in m) for i in V],flush=True)

        optional = {v(i,j) for i in K for j in bits(C & ~B[i] & ~(1<<i))}
        domain = defaultdict(list)
        for xs in sorted(zero):
            active = optional.intersection(xs)
            if not active: continue
            a = pool.id()
            for e in active: domain[e].append(a)
            if len(xs)>1:
                for cl in CardEnc.atmost(lits=list(xs),bound=1,vpool=pool).clauses:
                    s.add_clause([-a]+cl)
        for e in sorted(optional):
            i,j = divmod(e-1,18)
            s.add_clause([-e,-high[i],high[j]]+domain[e])
        ans = solve(15)
        if ans:
            m = {x for x in s.get_model() if x>0}
            print("all-core-critical sample",p,q,[mask(j for j in V if j!=i and v(i,j) in m) for i in V],flush=True)
        return fixed,ans

start = monotonic()
totals = Counter()
for idx in list(range(27,49))+list(range(27)):
    if monotonic()-start > 258:
        print("stopped before orbit",idx,flush=True)
        break
    p,q,w = reps[idx]
    fixed,allcore = test(p,q)
    totals[str((fixed,allcore))] += w
    print(idx,(p,q),w,"strong + fixed-critical / strong + all-core-critical",fixed,allcore,flush=True)
print("labeled pairs by result",sorted(totals.items()),"elapsed",round(monotonic()-start,1))
```
