```python
from collections import Counter
from itertools import accumulate
from math import comb, gcd, prod
import random, time
import networkx as nx
import numpy as np

rng = random.Random(261006419)
shapes = [(3,4), (3,5), (4,5), (2,3,4), (2,4,5), (3,4,5),
          (4,4,5), (2,3,2,4), (2,3,4,5), (2,4,3,5), (3,4,3,5),
          (3,4,4,5)]
start = time.monotonic()

def graph(shape):
    r = len(shape)
    offsets = [0, *accumulate(shape)]
    G = nx.DiGraph()
    G.add_nodes_from(range(offsets[-1]))
    for i, a in enumerate(shape):
        j = (i+1) % r
        b = shape[j]
        p = rng.choice((0.3, 0.45, 0.6, 0.75, 0.9))
        while True:
            rows = [[v for v in range(b) if rng.random() < p] for _ in range(a)]
            if all(rows) and len(set().union(*rows)) == b:
                break
        for u, row in enumerate(rows):
            for v in row:
                G.add_edge(offsets[i]+u, offsets[j]+v, w=int(j == 0))
    return G

def prepare(G, K):
    n = len(G)
    up = nx.single_source_dijkstra_path_length(G, 0, weight="w")
    down = nx.single_source_dijkstra_path_length(G.reverse(copy=False), 0, weight="w")
    widths = [1+K*(up[v]+down[v]) for v in range(n)]
    scopes = [{u,v} for u,v in G.edges if u and v]
    scopes += [{v} for v in range(1,n)]
    alive = set(range(1,n))
    steps = []
    big = prod(widths) >= 2**63
    while alive:
        best = None
        for v in sorted(alive):
            bag = set().union(*(s for s in scopes if v in s))
            score = (prod(widths[u] for u in bag), len(bag), v)
            if best is None or score < best[0]:
                best = (score, v, bag)
        (cells, _, _), v, bag = best
        if cells > (150000 if big else 1200000):
            return None
        alive.remove(v)
        scopes = [s for s in scopes if v not in s]
        if len(bag) > 1:
            scopes.append(bag-{v})
        steps.append((v, tuple(sorted(bag))))
    return up, down, steps

def count(G, plan, k):
    if k == 0:
        return 1
    up, down, steps = plan
    X = [np.arange(-k*down[v], k*up[v]+1) for v in G]
    dtype = object if prod(map(len, X)) >= 2**63 else np.int64
    F = [((v,), np.ones(len(X[v]), dtype=bool)) for v in range(1,len(G))]
    for u,v,w in G.edges.data("w"):
        if not (u and v):
            continue  # These constraints are already enforced by the path bounds.
        a = X[v][None,:] - X[u][:,None] <= k*w
        F.append(((u,v), a) if u<v else ((v,u), a.T))
    total = 1
    for v, bag in steps:
        keep, A = [], None
        for scope, f in F:
            if v not in scope:
                keep.append((scope,f))
                continue
            g = f.reshape(tuple(len(X[u]) if u in scope else 1 for u in bag))
            A = g if A is None else A*g
        B = A.sum(axis=bag.index(v), dtype=dtype)
        rem = tuple(u for u in bag if u != v)
        if rem:
            keep.append((rem,B))
        else:
            total *= int(B)
        F = keep
    return total

def gamma(n,s,L):
    g = []
    for i in range(len(L)):
        h = sum((-1)**j * comb(n,j)*L[i-j] for j in range(i+1))
        g.append(h-sum(comb(s-2*a,i-a)*x for a,x in enumerate(g)))
    return tuple(g)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    d = gcd(*p)
    return [x//d for x in p] if d>1 else p

def negative_rooted(g):
    # Exact Sturm count, comparing distinct negative roots to distinct complex roots.
    f = primitive(list(g))
    if len(f)==1:
        return True
    D = len(f)-1
    seq = [f, primitive([i*f[i] for i in range(1,len(f))])]
    while True:
        a, b = seq[-2:]
        a = a[:]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            c, t = a[-1]*(1 if b[-1]>0 else -1), abs(b[-1])
            a = [t*x for x in a]
            for j,y in enumerate(b):
                a[shift+j] -= c*y
            a = primitive(a)
        if not a:
            break
        seq.append([-x for x in a])
    def changes(xs):
        z = [x>0 for x in xs if x]
        return sum(a!=b for a,b in zip(z,z[1:]))
    neg = changes([(-1)**(len(p)-1)*p[-1] for p in seq])-changes([p[0] for p in seq])
    return neg == D-(len(seq[-1])-1)

stat = {z:Counter() for z in shapes}
minima, profiles, witness = {}, {z:set() for z in shapes}, {}
root_cache = {}
hit = None
for rep in range(600):
    for shape in shapes:
        if time.monotonic()-start > 185:
            break
        G = graph(shape)
        U = G.to_undirected()
        st = stat[shape]
        st['draw'] += 1
        if not nx.is_strongly_connected(G) or not nx.is_biconnected(U) or nx.check_planarity(U)[0]:
            continue
        n, r = len(G), len(shape)
        s = n-r
        plan = prepare(G,s//2)
        if plan is None:
            st['resource_skip'] += 1
            continue
        L = tuple(count(G,plan,k) for k in range(s//2+1))
        g = gamma(n,s,L)
        st['tested'] += 1
        st['entries_i>0'] += len(g)-1
        st['zero_entries'] += g[1:].count(0)
        profiles[shape].add(g)
        minima[shape] = tuple(map(min, zip(minima.get(shape,g),g)))
        if min(g)<0:
            hit = (shape,sorted(G.edges),L,g)
            print("NEGATIVE",hit,flush=True)
            break
        if g not in root_cache:
            root_cache[g] = negative_rooted(g)
        if not root_cache[g]:
            st['nonreal'] += 1
            if 'nonreal' not in witness:
                witness['nonreal'] = (shape,sorted(G.edges),L,g)
        if r not in witness or (s,-g[-1]) > witness[r][0]:
            witness[r] = ((s,-g[-1]),shape,sorted(G.edges),L,g)
    if hit or time.monotonic()-start > 185:
        break
for z in shapes:
    print(z, dict(stat[z]), "distinct_profiles",len(profiles[z]),"coordinate_minima",minima.get(z))
for key,val in witness.items():
    print("witness",key,val)
```
