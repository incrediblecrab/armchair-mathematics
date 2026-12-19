```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Generate backwards-feasible degree multisets. Delete a minimum-degree
# vertex: for degree 3, cap the triangle; for degree 4, add a missing
# diagonal of the link. At most one of the two diagonals exists outside
# the star. Surviving degrees never increase under either reduction.
target = {}
allowed = defaultdict(set)
for n in range(12, 16):
    for h in (4, 6):
        s = 6 + h // 2
        if n >= s + h:
            seq = tuple([4]*s + [6]*(n-s-h) + [7]*h)
            target[seq] = (n, h)
            allowed[n].add(seq)

for n in range(15, 4, -1):
    for seq in allowed[n]:
        r = seq[0]
        # At most seven original vertices have degree >4. Thus a reduced
        # graph with min degree 5 would have <=7 vertices, impossible by Euler.
        assert r in (3, 4)
        other = list(seq[1:])
        for loss in combinations_with_replacement(sorted(set(other)-{3}), 6-r):
            if any(other.count(d) < loss.count(d) for d in set(loss)):
                continue
            p = other.copy()
            for d in loss:
                p.remove(d)
            p.extend(d-1 for d in loss)
            if max(p) <= n-2:
                allowed[n-1].add(tuple(sorted(p)))

def map_code(faces, deg):
    # A rooted directed edge and a rotation sense determine a traversal.
    # Minimize its lossless rotation encoding over invariantly selected roots.
    n = len(deg)
    cw = [{} for _ in deg]
    ccw = [{} for _ in deg]
    for a,b,c in faces:
        for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
            cw[u][v] = w
            ccw[u][w] = v
    sig = [(deg[u], tuple(sorted(deg[v] for v in cw[u]))) for u in range(n)]
    freq = Counter(sig)
    root_sig = min(freq, key=lambda s: (freq[s],s))
    best = None
    for a in range(n):
        if sig[a] != root_sig:
            continue
        second = min(sig[v] for v in cw[a])
        for b in cw[a]:
            if sig[b] != second:
                continue
            for rot in (cw,ccw):
                queue = [(a,b)]
                label = [-1]*n
                label[a] = 0
                code = bytearray()
                for u,first in queue:
                    v = first
                    while True:
                        if label[v] == -1:
                            label[v] = len(queue)
                            queue.append((v,u))
                        code.append(1+label[v])
                        v = rot[u][v]
                        if v == first:
                            break
                    code.append(0)
                if best is None or code < best:
                    best = code
    return bytes(best)

@lru_cache(None)
def feasible(seq, up, r):
    p = list(seq)
    for d in up:
        p.remove(d)
    p.extend(d+1 for d in up)
    p.append(r)
    return min(p) == r and tuple(sorted(p)) in allowed[len(p)]

def next_level(level):
    out = {}
    for F,D in level:
        n = len(D)
        seq = tuple(sorted(D))
        def insert(faces, up, r):
            deg = list(D) + [r]
            for u in up:
                deg[u] += 1
            key = map_code(faces, deg)
            if key not in out:
                out[key] = (faces,tuple(deg))
        edge = {}
        for i,(a,b,c) in enumerate(F):
            if feasible(seq, tuple(sorted((D[a],D[b],D[c]))), 3):
                insert(F[:i]+F[i+1:]+((a,b,n),(b,c,n),(c,a,n)), (a,b,c), 3)
            for u,v,x in ((a,b,c),(b,c,a),(c,a,b)):
                if (v,u) in edge:
                    j,y = edge[v,u]
                    if feasible(seq, tuple(sorted((D[x],D[y]))), 4):
                        rest = F[:j]+F[j+1:i]+F[i+1:]
                        insert(rest+((u,n,x),(n,v,x),(v,n,y),(n,u,y)), (x,y), 4)
                else:
                    edge[u,v] = (i,x)
    return list(out.values())

def dual(F):
    G = nx.Graph()
    G.add_nodes_from(range(len(F)))
    edge = {}
    for i,(a,b,c) in enumerate(F):
        for u,v in ((a,b),(b,c),(c,a)):
            if (v,u) in edge:
                G.add_edge(i,edge.pop((v,u)))
            else:
                edge[u,v] = i
    assert not edge and all(d == 3 for _,d in G.degree())
    return G

def odd_girth(G):
    ans = 2*len(G)+1
    for s in G:
        dist = [-1]*(2*len(G))
        dist[2*s] = 0
        q = deque([2*s])
        while q:
            z = q.popleft()
            if z == 2*s+1:
                ans = min(ans,dist[z])
                break
            for v in G[z//2]:
                t = 2*v + (1-z%2)
                if dist[t] < 0:
                    dist[t] = dist[z]+1
                    q.append(t)
    return ans

def integerize(values):
    f = [Fraction(float(x)).limit_denominator(10**6) for x in values]
    d = lcm(*(x.denominator for x in f))
    return [int(x*d) for x in f], d

def exact_chi(G):
    sets = list(nx.find_cliques(nx.complement(G)))
    A = np.zeros((len(G),len(sets)))
    for j,S in enumerate(sets):
        A[S,j] = 1
    lp = linprog(np.ones(len(sets)), A_ub=-A, b_ub=-np.ones(len(G)),
                 bounds=(0,None), method="highs-ds")
    assert lp.success, lp.message
    p,b = integerize(lp.x)
    w,_ = integerize(-lp.ineqlin.marginals)
    assert min(p) >= 0 and min(w) >= 0
    cover = [0]*len(G)
    coloring = []
    for S,t in zip(sets,p):
        if t:
            for v in S:
                cover[v] += t
            coloring.append((hex(sum(1<<v for v in S)),t))
    M = max(sum(w[v] for v in S) for S in sets)
    upper = Fraction(sum(p), b)
    lower = Fraction(sum(w), M)
    assert min(cover) >= b and upper == lower, (min(cover), b, upper, lower)
    return upper, (w,M), (b,coloring)

level = [(((0,1,2),(0,3,1),(1,3,2),(2,3,0)), (3,3,3,3))]
girths = defaultdict(Counter)
chis = defaultdict(Counter)
best = None
for n in range(5,16):
    level = next_level(level)
    for F,D in level:
        group = target.get(tuple(sorted(D)))
        if group is None:
            continue
        G = dual(F)
        g = odd_girth(G)
        girths[group][g] += 1
        if g < 7:
            continue
        value,lower,upper = exact_chi(G)
        chis[group][value] += 1
        if best is None or value > best[0]:
            best = (value,group,F,lower,upper)
    print("order",n,"feasible triangulations",len(level),flush=True)
    for group in sorted(target.values()):
        if group[0] == n:
            print("  (order,heptagons)",group,"odd girths",dict(girths[group]),
                  "certified chi_f",{str(k):v for k,v in sorted(chis[group].items())},
                  flush=True)
if best:
    value,group,F,(w,M),(b,coloring) = best
    print("MAX",str(value),"group",group,"2*sum(w)-5*M",2*sum(w)-5*M)
    print("oriented triangulation faces (dual vertex IDs in list order):",F)
    print("integer lower certificate:",w,"M =",M)
    print("upper certificate b =",b,"(independent-set hex mask, multiplicity):",coloring)
else:
    print("No eligible dual.")
```
