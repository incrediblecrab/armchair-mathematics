```python
from fractions import Fraction as F
from math import lcm, gcd
from functools import reduce
import networkx as nx

L, R = (12, 13, 3), (11, 7, 5)
paths = [(0,1,2,3,4,0), (4,5,6,0), (6,7,8,1),
         (8,9,10,2), (9,11,12,13,10)]
edges = [(a,b) for path in paths for a,b in zip(path,path[1:])]
edge_masks = [(1<<a)|(1<<b) for a,b in edges]
sets = [m for m in range(1<<14) if all(m&e != e for e in edge_masks)]
sets.sort(key=lambda m: (-m.bit_count(), m))
members = {m: tuple(v for v in range(14) if m>>v&1) for m in sets}

def port(m, ports):
    return sum(((m>>v)&1)<<i for i,v in enumerate(ports))

groups = [[tuple(m for m in sets if not (port(m,L)&s) and port(m,R)==t)
           for t in range(8)] for s in range(8)]
assert all(g for row in groups for g in row)

def transfer(w, k):
    scores = {m: sum(w[v] for v in members[m]) for m in sets}
    pick = [[max(g, key=scores.__getitem__) for g in row] for row in groups]
    M = [[scores[m] for m in row] for row in pick]
    best, walk = -1, None
    for start in range(8):
        dp = {start: (0, ())}
        for _ in range(k):
            dp = {t: max((a+M[s][t], seq+(pick[s][t],))
                         for s,(a,seq) in dp.items()) for t in range(8)}
        if dp[start][0] > best:
            best, walk = dp[start]
    assert all(not (port(walk[i-1],R)&port(walk[i],L)) for i in range(k))
    return best, walk, M

def counts(walk):
    return [sum((m>>v)&1 for m in walk) for v in range(14)]

def integral(xs):
    d = lcm(*(F(x).denominator for x in xs))
    ns = [int(x*d) for x in xs]
    g = reduce(gcd, ns)
    return [a//g for a in ns]

def solve(k):
    G = nx.Graph()
    G.add_nodes_from(range(14*k))
    for i in range(k):
        G.add_edges_from((14*i+a,14*i+b) for a,b in edges)
        G.add_edges_from((14*i+r,14*((i+1)%k)+l) for r,l in zip(R,L))
    alpha, walk, _ = transfer([1]*14, k)
    print("k,n,edges,degree range,triangles,planar,alpha:", k, len(G),
          G.number_of_edges(), (min(dict(G.degree()).values()), max(dict(G.degree()).values())),
          sum(nx.triangles(G).values())//3, nx.check_planarity(G)[0], alpha, flush=True)

    # Exact restricted master: maximize sum(x_j) subject to
    # sum_j (k+1-count_j[v])*x_j <= 1 for each vertex type v.
    # Dividing x by sum(x) gives a law on walks; normalizing the dual
    # prices gives weights for the next exact separation call.
    T = [[F(int(i==j)) for j in range(14)] for i in range(14)]
    h, z, basis = [F(1)]*14, [F(0)]*14, list(range(14))
    walks = []
    while True:
        c = counts(walk)
        col = [k+1-a for a in c]
        for row in T:
            row.append(sum(q*a for q,a in zip(row[:14],col)))
        z.append(sum(q*a for q,a in zip(z[:14],col))-1)
        walks.append(walk)
        while True:
            e = next((j for j,q in enumerate(z) if q<0), None)
            if e is None:
                break
            b = min((i for i in range(14) if T[i][e]>0),
                    key=lambda i: (h[i]/T[i][e],basis[i]))
            piv = T[b][e]
            T[b] = [q/piv for q in T[b]]
            h[b] /= piv
            for i in range(14):
                if i != b and (q := T[i][e]):
                    T[i] = [a-q*d for a,d in zip(T[i],T[b])]
                    h[i] -= q*h[b]
            q = z[e]
            z = [a-q*d for a,d in zip(z,T[b])]
            basis[b] = e
        total = sum(z[:14])
        assert total == sum(h[i] for i,j in enumerate(basis) if j>=14) > 0
        lower = k+1-1/total
        w = integral(z[:14])
        A, walk, M = transfer(w, k)
        upper = F(A,sum(w))
        assert lower <= upper
        if lower == upper:
            break
        assert walk not in walks

    law = [(h[i]/total, walks[j-14]) for i,j in enumerate(basis) if j>=14 and h[i]]
    assert sum(p for p,_ in law)==1
    marg = [sum(p*counts(seq)[v]/k for p,seq in law) for v in range(14)]
    assert min(marg)==upper/k
    print("optimal normalized A, threshold, chi_f:", upper, F(3*k,8), k/upper)
    print("integer patch weights, ring W, ring A:", w, k*sum(w), A)
    print("M rows:", M)
    print("orbit law (integer multiplicity, patch masks; rotate uniformly):",
          list(zip(integral([p for p,_ in law]), [seq for _,seq in law])), flush=True)

print("independent patch masks:", len(sets))
for k in (3,5,7):
    solve(k)
```
