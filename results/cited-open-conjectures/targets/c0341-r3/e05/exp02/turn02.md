```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def canonical_edges(G):
    return sorted(tuple(sorted(e)) for e in G.edges)

def reference():
    base = [2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1]
    inc = {2,5,6,12,14,15,17,24,29}
    G = nx.empty_graph(12)
    for i,(u,v) in enumerate(canonical_edges(nx.icosahedral_graph())):
        L = base[i] + 2*(i in inc)
        n = len(G)
        nx.add_path(G, [u,*range(n,n+L-1),v])
    return G

def test_integral(G,name):
    n = len(G)
    edges = canonical_edges(G)
    var = lambda v,c: 1+7*v+c
    clauses = []
    for v in range(n):
        for X in combinations(range(7),4):
            clauses.append([-var(v,c) for c in X])
        for X in combinations(range(7),5):
            clauses.append([var(v,c) for c in X])
    guards = [1+7*n+i for i in range(len(edges))]
    for (u,v),g in zip(edges,guards):
        for c in range(7):
            clauses.append([g,-var(u,c),-var(v,c)])
    terminals = [0b0100011,0b1001100,0b0010101,0b0011010]
    assert all(t.bit_count()==3 for t in terminals)
    K = list(combinations(range(4),2))
    assert [(terminals[i]&terminals[j]).bit_count() for i,j in K]==[0,1,1,1,1,1]
    hist = Counter()
    failures = []
    assembled = 0

    with Solver(name='g4', bootstrap_with=clauses) as sat:
        def witness(i,r):
            u,v = edges[i]
            a = [g if j==i else -g for j,g in enumerate(guards)]
            a.extend(var(u,c) for c in range(3))
            a.extend(var(v,c) for c in [*range(r),*range(3,6-r)])
            if not sat.solve(assumptions=a):
                return None
            m = {x for x in sat.get_model() if x>0}
            phi = [sum(1<<c for c in range(7) if var(w,c) in m) for w in range(n)]
            assert all(t.bit_count()==3 for t in phi)
            assert all(not(phi[x]&phi[y]) for j,(x,y) in enumerate(edges) if j!=i)
            assert (phi[u]&phi[v]).bit_count()==r
            return phi

        assert sat.solve(assumptions=[-g for g in guards])
        m = {x for x in sat.get_model() if x>0}
        zero = [sum(1<<c for c in range(7) if var(w,c) in m) for w in range(n)]
        assert all(t.bit_count()==3 for t in zero) and all(not(zero[u]&zero[v]) for u,v in edges)

        for i,(u,v) in enumerate(edges):
            square = any(G.has_edge(a,b) for a in G[u] if a!=v for b in G[v] if b!=u)
            one = witness(i,1)
            top = one if square else witness(i,3)
            hist[(square,one is not None,top is not None)] += 1
            if one is None or top is None:
                failures.append(((u,v),square,one is not None,top is not None))
            if one is None:
                continue
            # Assemble six copies by permuting the actual seven colors, no scaling.
            for j,h in K:
                dst = terminals[j],terminals[h]
                phi = one if dst[0]&dst[1] else zero
                src = phi[u],phi[v]
                def classes(pair):
                    return sorted(range(7),key=lambda c:((pair[0]>>c)&1,(pair[1]>>c)&1,c))
                perm = dict(zip(classes(src),classes(dst)))
                psi = [sum(1<<perm[c] for c in range(7) if mask>>c&1) for mask in phi]
                assert (psi[u],psi[v])==dst and all(t.bit_count()==3 for t in psi)
                assert all(not(psi[x]&psi[y]) for h0,(x,y) in enumerate(edges) if h0!=i)
            assembled += 1
    print(name, "square / overlap-1 feasible / geometric maximum attained:",dict(hist),
          "verified (7:3) assemblies:",assembled,"failures:",failures,flush=True)

test_integral(reference(),"icosahedral")
G = nx.cycle_graph(9)
y = 0
for d in range(2,6):
    u,v = sorted(G[y])
    z = len(G)
    G.add_edges_from([(z,u),(z,v)])
    nx.add_path(G,[y,*range(z+1,z+7),z])
    y = z+3
    test_integral(G,"sharp nested depth "+str(d))
```
