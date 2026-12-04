```python
from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import product
from random import Random
import networkx as nx

def prism():
    H = nx.Graph()
    for i in range(3):
        j = (i + 1) % 3
        H.add_edges_from([(i,j), (i+3,j+3), (i,i+3)])
        H.add_edges_from((6+i,v) for v in (i,j,i+3,j+3))
    return H

def experiment(H, k, seeds, strata):
    g = 2*k + 3
    E = sorted(tuple(sorted(e)) for e in H.edges())
    n = len(H)
    adj = [[] for _ in range(n)]
    for e,(u,v) in enumerate(E):
        adj[u].append((v,e))
        adj[v].append((u,e))
    rng = Random(107203 + k)
    samples = defaultdict(dict)
    for name,s in seeds:
        p = tuple(map(int,s))
        assert len(p) == len(E)
        samples[p.count(k+1)][p] = name

    # Change one integer label at a time. With edge e removed, the
    # shortest return paths of both parities give the exact feasible interval.
    for step in range(24000):
        if step % 300 == 0:
            p = list(map(int,rng.choice(seeds)[1]))
        e = rng.randrange(len(E))
        u,v = E[e]
        dist = [10**5]*(2*n)
        dist[2*u] = 0
        Q = [(0,2*u)]
        while Q:
            d,x = heappop(Q)
            if d != dist[x]:
                continue
            for y,f in adj[x//2]:
                if e == f:
                    continue
                for L in (2*p[f],g-2*p[f]):
                    a = 2*y + ((x ^ L) & 1)
                    if d+L < dist[a]:
                        dist[a] = d+L
                        heappush(Q,(d+L,a))
        vals = [i for i in range(1,k+2)
                if 2*i+dist[2*v+1] >= g and g-2*i+dist[2*v] >= g]
        assert p[e] in vals
        p[e] = max(vals) if rng.random() < .32 else rng.choice(vals)
        t = p.count(k+1)
        if t in strata and len(samples[t]) < 12:
            samples[t].setdefault(tuple(p),"walk")
        if all(len(samples[t]) >= 12 for t in strata):
            break

    def price(p):
        branches = [(u,v,L) for i,(u,v) in enumerate(E)
                    for L in (2*p[i], g-2*p[i])]
        A = [[] for _ in range(n)]
        units = []
        G = nx.Graph()
        paths = []
        fresh = n
        for b,(u,v,L) in enumerate(branches):
            A[u].append((v,b,L))
            A[v].append((u,b,L))
            if L == 1:
                units.append((u,v))
            P = [u,*range(fresh,fresh+L-1),v]
            fresh += L-1
            paths.append(P)
            nx.add_path(G,P)
        assert nx.check_planarity(G)[0]
        tight = set()
        # This includes the two-branch lenses. Private interiors imply
        # every simple cycle projects to one of the walks considered here.
        def visit(s,u,seen,bits,d):
            for v,b,L in A[u]:
                B = 1 << b
                nd = d+L
                if bits & B or nd > g:
                    continue
                if v == s:
                    if nd % 2:
                        assert nd == g, ("short odd cycle",p,nd)
                        tight.add(bits | B)
                elif v > s and not (seen >> v & 1) and nd < g:
                    visit(s,v,seen | (1 << v),bits | B,nd)
        for s in range(n):
            visit(s,s,1 << s,0,0)
        assert tight
        tight = sorted(tight)
        witnesses = []
        for m in range(1 << n):
            if any((m >> u) & (m >> v) & 1 for u,v in units):
                continue
            defects = sum(1 << b for b,(u,v,L) in enumerate(branches)
                          if ((m >> u) ^ (m >> v) ^ L) & 1)
            if all((defects & C).bit_count() == 1 for C in tight):
                witnesses.append(m)
        assert witnesses, ("no common one-defect mask",p)
        m = witnesses[0]

        # Reconstruct a single independent set attaining every cycle's
        # upper bound, and verify W and A with unnormalized unit cycle masses.
        S = {v for v in range(n) if m >> v & 1}
        for (u,v,L),P in zip(branches,paths):
            a,c = (m >> u) & 1, (m >> v) & 1
            want = (a ^ c ^ L) & 1
            for interior in product((0,1),repeat=L-1):
                X = (a,*interior,c)
                if (all(x*y == 0 for x,y in zip(X,X[1:]))
                    and sum(x == y for x,y in zip(X,X[1:])) == want):
                    S.update(w for w,x in zip(P,X) if x)
                    break
            else:
                raise AssertionError((u,v,L,m))
        assert all(not (u in S and v in S) for u,v in G.edges())
        weights = Counter()
        for C in tight:
            vertices = {v for b,P in enumerate(paths) if C >> b & 1 for v in P}
            assert len(vertices) == g and len(vertices & S) == g//2
            weights.update(vertices)
        W,Amax = sum(weights.values()),sum(weights[v] for v in S)
        assert (W,Amax) == (g*len(tight), (g//2)*len(tight))
        return len(tight),len(witnesses),m,W,Amax

    for t,bucket in sorted(samples.items()):
        if not bucket:
            continue
        results = []
        for p,name in bucket.items():
            r = price(p)
            results.append(r)
            if name != "walk" or (k == 4 and t == 5 and len(results) == 1):
                print("profile",k,name,"".join(map(str,p)),"units",t,
                      "(tight cycles, common masks, first mask, W, A)",r)
        print("stratum",k,t,"profiles",len(results),"tight cycle range",
              (min(r[0] for r in results),max(r[0] for r in results)),
              "common mask range",(min(r[1] for r in results),max(r[1] for r in results)),
              "exact max_lambda min_mask = 1")

experiment(nx.icosahedral_graph(),3,[
    ("I","432434111134112233132212414344"),
    ("J","332111344344331323434123411142"),
    ("R","123421144244123221424442324443")],range(5,9))
experiment(prism(),4,[("q","542111545144211231133")],range(6))
```
