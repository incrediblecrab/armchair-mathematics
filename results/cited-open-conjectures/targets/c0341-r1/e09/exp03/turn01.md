```python
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
from pysat.card import ITotalizer
from pysat.solvers import Solver

def expand(G, v):
    x, y = sorted(G[v])
    n = len(G)
    H = G.copy()
    H.add_edges_from([(x,n), (y,n), (v,n+1), (n+1,n+2), (n+2,n)])
    return H

def next_level(level, cap):
    buckets = defaultdict(list)
    for G, history in level:
        for v in sorted(G):
            if G.degree(v) != 2:
                continue
            H = expand(G, v)
            degs = tuple(sorted(d for _, d in H.degree()))
            if cap and degs[-1] > cap:
                continue
            key = (degs, nx.weisfeiler_lehman_graph_hash(H))
            if not any(nx.is_isomorphic(H, Q) for Q, _ in buckets[key]):
                buckets[key].append((H, history + (v,)))
    return [t for bucket in buckets.values() for t in bucket]

def alpha(G, weights):
    nb = [sum(1 << u for u in G[v]) for v in range(len(G))]
    @lru_cache(None)
    def f(S):
        if not S:
            return 0
        v = (S & -S).bit_length() - 1
        T = S ^ (1 << v)
        return max(f(T), weights[v] + f(T & ~nb[v]))
    return f((1 << len(G)) - 1)

def short_cycles(G, edges, cutoff):
    eid = {e:i for i,e in enumerate(edges)}
    ans = []
    def visit(path):
        u = path[-1]
        for v in G[u]:
            if v == path[0]:
                if len(path) % 2 and len(path) >= 3 and path[1] < u:
                    ans.append(tuple(eid[tuple(sorted(pair))]
                                     for pair in zip(path, path[1:] + [v])))
            elif len(path) < cutoff and v > path[0] and v not in path:
                visit(path + [v])
    for u in G:
        visit([u])
    return ans

def optimize(cycles, m, k):
    req = [(C, (2*k+3-len(C))//2) for C in cycles if len(C) < 2*k+3]
    assert req and all(1 <= b <= 2 for _, b in req)
    height = max(b for _, b in req)
    ids = [[1+height*e+j for j in range(height)] for e in range(m)]
    clauses = [[-row[j], row[j-1]] for row in ids for j in range(1,height)]
    for C, b in req:
        L = [t for e in C for t in ids[e]]
        if b == 1:
            clauses.append(L)
        else:
            clauses.extend(L[:i] + L[i+1:] for i in range(len(L)))
    s = [0]*m
    while True:
        unmet = [C for C,b in req if sum(s[e] for e in C) < b]
        if not unmet:
            break
        counts = Counter(e for C in unmet for e in C if s[e] < height)
        s[max(counts, key=counts.get)] += 1
    lo, hi = 0, sum(s)
    with ITotalizer(lits=sum(ids, []), ubound=hi, top_id=height*m) as tot:
        with Solver(name='g4', bootstrap_with=clauses + tot.cnf.clauses) as sol:
            while lo < hi:
                mid = (lo+hi)//2
                if sol.solve(assumptions=[-tot.rhs[mid]]):
                    model = set(sol.get_model())
                    s = [sum(t in model for t in row) for row in ids]
                    hi = sum(s)
                    assert hi <= mid
                else:
                    lo = mid+1
            assert not hi or not sol.solve(assumptions=[-tot.rhs[hi-1]])
    assert sum(s) == hi and all(sum(s[e] for e in C) >= b for C,b in req)
    return hi, s

def odd_girth(G):
    # A shortest odd closed walk, minimized over its root, is a shortest odd cycle.
    Q = nx.Graph()
    for u,v in G.edges:
        Q.add_edge((u,0),(v,1))
        Q.add_edge((u,1),(v,0))
    return min(nx.shortest_path_length(Q,(v,0),(v,1)) for v in G)

level = [(nx.cycle_graph(5), ())]
for depth in range(1,7):
    level = next_level(level, None if depth <= 4 else 4)
    if depth < 4:
        continue
    n = 5+3*depth
    hist = Counter()
    best = {}
    for G, h in level:
        assert nx.check_planarity(G)[0] and nx.triangles(G) == dict.fromkeys(G,0)
        E = sorted(tuple(sorted(e)) for e in G.edges)
        A = alpha(G, [1]*n)
        cycles = short_cycles(G, E, 7)
        delta = max(dict(G.degree()).values())
        for k in (2,3):
            D, s = optimize(cycles, len(E), k)
            margin = k*n-(2*k+1)*A-D
            group = (k, delta <= 4)
            hist[(group, A, D, margin)] += 1
            if group not in best or margin > best[group][0]:
                best[group] = (margin, G, h, E, A, D, s)
    print("n =", n, "nonisomorphic expansion seeds =", len(level), flush=True)
    for group in sorted(best):
        k, bounded = group
        print(" k, maxdeg<=4:", group, " (A,D,strict-test margin): multiplicity",
              {key[1:]:v for key,v in sorted(hist.items()) if key[0]==group})
        margin,G,h,E,A,D,s = best[group]
        H = G.copy()
        for (u,v), t in zip(E,s):
            if t:
                z = len(H)
                H.remove_edge(u,v)
                nx.add_path(H, [u]+list(range(z,z+2*t))+[v])
        g = odd_girth(H)
        assert g >= 2*k+3 and len(H) == n+2*D
        assert alpha(H, [1]*len(H)) == A+D
        print(" witness: expansion vertices", h, "nonzero (u,v,s)",
              [(*e,t) for e,t in zip(E,s) if t],
              "odd girth", g, "w(V),alpha_w", (len(H), A+D), flush=True)
```
