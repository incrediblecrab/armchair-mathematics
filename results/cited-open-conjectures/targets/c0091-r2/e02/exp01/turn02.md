```python
from collections import defaultdict, Counter
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

def colour(G, k):
    V = sorted(G)
    def x(i,h): return 1+i*k+h
    F = []
    top = len(V)*k
    for i in V:
        row = [x(i,h) for h in range(k)]
        F.append(row)
        F.extend([-a,-b] for a,b in combinations(row,2))
        for h in range(1,k):
            F.append([-x(i,h)]+[x(j,h-1) for j in V if j<i])
    for i,j in G.edges:
        F.extend([-x(i,h),-x(j,h)] for h in range(k))
    for i in V:
        N = list(G[i])
        if len(N)!=3: continue
        F.extend([-x(j,h) for j in N] for h in range(k))
        eq = []
        for a,b in combinations(N,2):
            top += 1
            eq.append(top)
            F.extend([-top,-x(a,h),x(b,h)] for h in range(k))
        F.append(eq)
    with Solver(name='g3', bootstrap_with=F) as s:
        if not s.solve(): return None
        M = set(s.get_model())
    c = [next(h for h in range(k) if x(i,h) in M) for i in V]
    assert all(c[a]!=c[b] for a,b in G.edges)
    assert all(len({c[b] for b in G[a]})==2 for a in G if G.degree(a)==3)
    return c

def expansions(D,n):
    for G in D.get(n-2,[]):
        a,b = n-2,n-1
        for (u,v),(s,t) in combinations(G.edges,2):
            J = G.copy()
            J.remove_edges_from([(u,v),(s,t)])
            J.add_edges_from([(u,a),(v,a),(s,b),(t,b),(a,b)])
            yield J
    for G in D.get(n-4,[]):
        a,b,c,d = range(n-4,n)
        for u,v in G.edges:
            J = G.copy()
            J.remove_edge(u,v)
            J.add_edges_from([(u,a),(v,b),(a,c),(a,d),(b,c),(b,d),(c,d)])
            yield J
    for G in D.get(n-6,[]):
        a,b,c,d,p,y = range(n-6,n)
        for u,v in G.edges:
            J = G.copy()
            J.remove_edge(u,v)
            J.add_edges_from([(u,y),(v,y),(y,p),(p,a),(p,b),
                              (a,c),(a,d),(b,c),(b,d),(c,d)])
            yield J

# Each vertex signature records layer sizes and internal edge counts of
# its distance layers. It only filters candidates; VF2 decides isomorphism.
def fingerprint(G):
    n = len(G)
    adj = [sum(1<<j for j in G[i]) for i in range(n)]
    sig = []
    for i in range(n):
        layer = seen = 1<<i
        r = []
        while layer:
            nxt = internal = 0
            bits = layer
            while bits:
                bit = bits & -bits
                nb = adj[bit.bit_length()-1]
                bits ^= bit
                nxt |= nb
                internal += (nb & layer).bit_count()
            r.append((layer.bit_count(),internal//2))
            layer = nxt & ~seen
            seen |= layer
        s = tuple(r)
        G.nodes[i]['s'] = s
        sig.append(s)
    return tuple(sorted(sig))

def same(G,H):
    return nx.is_isomorphic(G,H,node_match=lambda a,b:a['s']==b['s'])

def g6(G):
    return nx.to_graph6_bytes(G,nodes=sorted(G),header=False).strip().decode()

D = {4:[nx.complete_graph(4)]}
expected = {4:1,6:2,8:5,10:19,12:85,14:509}
for n in range(4,15,2):
    if n>4:
        buckets = defaultdict(list)
        for J in expansions(D,n):
            B = buckets[fingerprint(J)]
            if not any(same(J,H) for H in B):
                B.append(J)
        D[n] = [G for B in buckets.values() for G in B]
    assert len(D[n])==expected[n], (n,len(D[n]),expected[n])
    outcome = Counter()
    for G in D[n]:
        if colour(G,4) is not None:
            outcome['4-SAT'] += 1
            continue
        c = colour(G,n)
        outcome['unrestricted-UNSAT' if c is None else 'GAP'] += 1
        print("rejected seed",n,repr(g6(G)),"unrestricted",c,flush=True)
    print("complete census",n,len(D[n]),dict(outcome),flush=True)
```
