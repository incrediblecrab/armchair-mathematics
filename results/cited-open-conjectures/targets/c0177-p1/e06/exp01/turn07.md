```python
from collections import Counter, deque
from itertools import combinations_with_replacement, permutations
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Two long cores share n satellite triangles, leaving exactly one free port
# per satellite. Complete them with k more triangles. Each added triangle
# is itself a short core: its three distinct neighbours are triangles.
# An edge between two added triangles makes each a satellite of the other.
atlas = nx.graph_atlas_g()

def skeletons(n, k):
    for J in atlas:
        if len(J) != k or max(dict(J.degree()).values()) > 3:
            continue
        deficit = [3 - J.degree(i) for i in range(k)]
        h = sum(deficit)
        if h > n or (n-h) % 2:
            continue
        if any(not any(deficit[i] for i in comp) for comp in nx.connected_components(J)):
            continue
        owner = tuple(i for i,d in enumerate(deficit) for _ in range(d)) + (-1,)*(n-h)
        matching = {(i,i+1) for i in range(h,n,2)}
        autos = nx.algorithms.isomorphism.GraphMatcher(J,J).isomorphisms_iter()
        signatures = {tuple(f[i] if i >= 0 else -1 for i in owner) for f in autos}
        group = [p for p in permutations(range(n))
                 if tuple(owner[p[i]] for i in range(n)) in signatures
                 and {tuple(sorted((p[i],p[j]))) for i,j in matching} == matching]
        F = nx.Graph()
        F.add_nodes_from(range(n+k))
        F.add_edges_from((n+i,n+j) for i,j in J.edges())
        F.add_edges_from((j,n+i) for j,i in enumerate(owner) if i >= 0)
        F.add_edges_from(matching)
        assert [F.degree(i) for i in range(n+k)] == [1]*n+[3]*k
        yield F, group

def canonical(c):
    j = c.index(0)
    q = c[j:]+c[:j]
    return min(q,(0,)+q[:0:-1])

def layouts(n,group):
    orders = [(0,)+p for p in permutations(range(1,n)) if p[0] < p[-1]]
    ix = {p:i for i,p in enumerate(orders)}
    actions = [[ix[canonical(tuple(g[v] for v in p))] for p in orders] for g in group]
    seen = set()
    for a,b in combinations_with_replacement(range(len(orders)),2):
        if (a,b) in seen:
            continue
        orbit = {tuple(sorted((f[a],f[b]))) for f in actions}
        seen.update(orbit)
        yield (orders[a],orders[b]),len(orbit)

def build(n,F,rows):
    N = 2*n+3*len(F)
    g = [set() for _ in range(N)]
    def edge(i,j):
        assert i != j and j not in g[i]
        g[i].add(j); g[j].add(i)
    def port(j,t): return 2*n+3*j+t
    for r,row in enumerate(rows):
        for i,j in enumerate(row):
            edge(r*n+j,r*n+row[i-1])
            edge(r*n+j,port(j,r))
    for j in F:
        for t in range(3): edge(port(j,t),port(j,(t+1)%3))
    def facing(i,j):
        return port(i,2 if i<n else sorted(F[i]).index(j))
    for i,j in F.edges():
        edge(facing(i,j),facing(j,i))
    assert all(len(a)==3 for a in g)
    q=[0]; visited={0}
    for i in q:
        for j in g[i]-visited: visited.add(j); q.append(j)
    assert len(visited)==N
    seeds = [tuple(range(r*n,(r+1)*n))+tuple(range(2*n,5*n)) for r in range(2)]
    seeds += [tuple(port(i,t) for i in [j]+sorted(F[j]) for t in range(3))
              for j in F if j>=n]
    return g,seeds

def test(g,seeds):
    n=len(g); V=list(range(1,n+1))
    near=[]; bans=[]
    def on(i): return 3*n+i+1
    def var(i,c): return 3*i+c+1
    abc=[[-on(i),var(i,0),var(i,1),var(i,2)] for i in range(n)]
    for i in range(n):
        q=deque([i]); ds={i:0}
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for v in g[u]:
                if v not in ds: ds[v]=ds[u]+1; q.append(v)
        for j,d in ds.items():
            if j<=i: continue
            near.append((i,j,d)); bans.append([-i-1,-j-1])
            for c,h in enumerate((1,1,2)):
                if d<=h: abc.append([-var(i,c),-var(j,c)])
    cuts=list(seeds); seed_min=None; tries=0
    with Solver(name='g4',bootstrap_with=abc) as A:
        assert all(not A.solve(assumptions=[on(i) for i in S]) for S in seeds)
        for k in range(1,n+1):
            bound=CardEnc.atmost(V,k,top_id=n,encoding=EncType.seqcounter).clauses
            with Solver(name='g4',bootstrap_with=bans+bound) as H:
                for S in cuts: H.add_clause([i+1 for i in S])
                while H.solve():
                    D={x-1 for x in H.get_model() if 1<=x<=n}
                    if seed_min is None: seed_min=k
                    tries+=1
                    if A.solve(assumptions=[on(i) for i in range(n) if i not in D]):
                        assert len(D)==k
                        m=set(A.get_model())
                        s=[3 if i in D else next(c for c in range(3) if var(i,c) in m)
                           for i in range(n)]
                        assert all(s[i]!=s[j] or d>(1,1,2,3)[s[i]] for i,j,d in near)
                        return seed_min,k,tries,''.join('ABCD'[c] for c in s)
                    S=tuple(sorted(x-on(0) for x in A.get_core()))
                    assert S and D.isdisjoint(S)
                    cuts.append(S); H.add_clause([i+1 for i in S])
            with Solver(name='g4',bootstrap_with=bans+[[i+1 for i in S] for S in cuts]) as H:
                if not H.solve():
                    assert all(not A.solve(assumptions=[on(i) for i in S]) for S in cuts)
                    print("COUNTEREXAMPLE edges",[(i,j) for i in range(n) for j in sorted(g[i]) if j>i],
                          "ABC-uncolourable sets",cuts,flush=True)
                    raise SystemExit
    raise AssertionError

start=monotonic()
for n,k in [(5,1),(5,3),(5,5),(5,7),(7,1),(7,3)]:
    hist=Counter(); sk=weighted=checks=0; hardest=None; complete=True
    for F,group in skeletons(n,k):
        sk+=1
        for rows,weight in layouts(n,group):
            g,seeds=build(n,F,rows)
            d,kmin,t,w=test(g,seeds)
            hist[d,kmin]+=1; weighted+=weight; checks+=t
            if hardest is None or (kmin,kmin-d,t)>hardest[0]:
                hardest=((kmin,kmin-d,t),sorted(tuple(sorted(e)) for e in F.edges()),rows,w)
            if monotonic()-start>266: complete=False; break
        if not complete: break
    if complete:
        # Every skeleton received all unordered pairs of unoriented cyclic orders.
        from math import factorial, comb
        assert weighted == sk*comb(factorial(n-1)//2+1,2)
    print("core length / added short cores",n,k,"complete",complete,
          "skeletons visited",sk,"layouts",sum(hist.values()),
          "(seed hitting minimum, actual D minimum)",sorted(hist.items()),
          "ABC extension tests",checks,"hardest (score,F,rows,witness)",hardest,flush=True)
    if not complete: break
```
