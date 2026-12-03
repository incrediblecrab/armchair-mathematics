```python
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
import random
import time

import networkx as nx
import numpy as np
from pysat.solvers import Minisat22
from scipy.optimize import linprog

def check_skeleton(G, holes):
    assert nx.is_connected(G) and nx.is_bipartite(G) and nx.check_planarity(G)[0]
    for h in holes:
        assert len(set(h)) == 8
        assert all(G.has_edge(h[i], h[(i+1) % 8]) for i in range(8))
        assert all(nx.shortest_path_length(G, h[i], h[i+4]) == 4 for i in range(4))

def cycle_mask(height):
    r = height % 5
    return (1 << r) | (1 << ((r+2) % 5))

def check_colors(G, C):
    assert all(c.bit_count() == 2 and 0 <= c < 32 for c in C)
    assert all(not (C[u] & C[v]) for u, v in G.edges)

# Grid: try eight height maps simultaneously, not a sample of hole patterns.
G = nx.Graph()
xy = []
def port(x, y, d):
    return 4*(4*y+x)+d
for y in range(4):
    for x in range(4):
        for d, (dx, dy) in enumerate(((0,-1),(1,0),(0,1),(-1,0))):
            xy.append((4*x+dx,4*y+dy))
            G.add_edge(port(x,y,d),port(x,y,(d+1)%4))
        if x:
            G.add_edge(port(x-1,y,1),port(x,y,3))
        if y:
            G.add_edge(port(x,y-1,2),port(x,y,0))
holes = []
for y in range(3):
    for x in range(3):
        holes.append([port(x,y,1),port(x+1,y,3),port(x+1,y,2),
                      port(x+1,y+1,0),port(x+1,y+1,3),port(x,y+1,1),
                      port(x,y+1,0),port(x,y,2)])
check_skeleton(G, holes)
grid_colors = []
for a,b in ((1,2),(2,1)):
    for sx in (-1,1):
        for sy in (-1,1):
            H = {0:0}
            q = deque([0])
            while q:
                u = q.popleft()
                for v in G[u]:
                    z = sx*a*(xy[v][0]-xy[u][0])+sy*b*(xy[v][1]-xy[u][1])
                    assert z != 0
                    t = H[u] + (1 if z > 0 else -1)
                    if v not in H:
                        H[v] = t
                        q.append(v)
                    assert H[v] == t
            C = [cycle_mask(H[v]) for v in range(len(G))]
            check_colors(G,C)
            grid_colors.append(C)
grid_t = Counter(sum((C[h[i]] & C[h[i+4]]).bit_count() for C in grid_colors)
                 for h in holes for i in range(4))
print("GRID: n,m,patterns, number of pairs by overlap in (40:16):",
      len(G),len(G.edges),4**9,dict(grid_t),flush=True)

# Icosahedron: top 0, bottom 11; A_i=1+i and B_i=6+i.
A = lambda i: 1+i%5
B = lambda i: 6+i%5
I = nx.Graph()
rings = []
for i in range(5):
    rings.extend([(A(i),A(i+1)),(B(i),B(i+1))])
    I.add_edges_from([(0,A(i)),(11,B(i)),(A(i),B(i)),(A(i+1),B(i))])
I.add_edges_from(rings)
key = lambda e: tuple(sorted(e))
faces = [t for t in combinations(range(12),3) if all(I.has_edge(*e) for e in combinations(t,2))]
kept = sorted(set(map(key,I.edges))-set(map(key,rings)))
F = {t:12+i for i,t in enumerate(faces)}
E = {e:32+i for i,e in enumerate(kept)}
Q = nx.Graph()
for e,c in E.items():
    Q.add_edges_from((c,v) for v in e)
    Q.add_edges_from((c,f) for t,f in F.items() if set(e)<=set(t))
octs = []
for u,v in rings:
    z,w = sorted((next(iter(set(t)-{u,v})) for t in F if {u,v}<=set(t)),
                 key=lambda j:j not in (0,11))
    octs.append([u,E[key((u,z))],F[key((u,v,z))],E[key((v,z))],
                 v,E[key((v,w))],F[key((u,v,w))],E[key((u,w))]])
check_skeleton(Q,octs)
pairs = [(h[i],h[i+4]) for h in octs for i in range(4)]
pair_index = {key(e):i for i,e in enumerate(pairs)}
perms = []
for swap in (0,1):
    for refl in (0,1):
        for r in range(5):
            p = {0:11 if swap else 0,11:0 if swap else 11}
            for layer in (0,1):
                for i in range(5):
                    j,L = (-i,1-layer) if swap else (i,layer)
                    if refl:
                        j = -j-L
                    p[(A,B)[layer](i)] = (A,B)[L](j+r)
            p.update({f:F[key(p[v] for v in t)] for t,f in F.items()})
            p.update({c:E[key(p[v] for v in e)] for e,c in E.items()})
            assert all(Q.has_edge(p[u],p[v]) for u,v in Q.edges)
            perms.append(tuple(pair_index[key((p[u],p[v]))] for u,v in pairs))
assert len(set(perms)) == 20
orbits = sorted(set(tuple(sorted({p[i] for p in perms})) for i in range(40)))
print("ICO: n,m,patterns,pair orbit sizes:",len(Q),len(Q.edges),4**10,
      list(map(len,orbits)),flush=True)

profiles = {}
def record(C):
    check_colors(Q,C)
    ov = [(C[u]&C[v]).bit_count() for u,v in pairs]
    profile = tuple(sum(ov[i] for i in o) for o in orbits)
    profiles.setdefault(profile,tuple(C))
    return ov

def universal():
    keys = list(profiles)
    res = linprog(np.zeros(len(keys)),A_ub=np.array(keys).T,
                  b_ub=list(map(len,orbits)),A_eq=np.ones((1,len(keys))),b_eq=[1],
                  bounds=(0,None),method="highs")
    if not res.success:
        return False
    support = [(Fraction(float(w)).limit_denominator(10**7),k)
               for k,w in zip(keys,res.x) if w>1e-10]
    assert sum(w for w,k in support)==1
    assert all(sum(w*k[j] for w,k in support)<=len(o) for j,o in enumerate(orbits))
    print("ICO UNIVERSAL exact orbit mixture (coefficient, overlap sums, vertex masks):")
    for w,k in support:
        print(str(w),k,profiles[k])
    return True

for u in Q:
    ds = nx.single_source_shortest_path_length(Q,u)
    record([cycle_mask(ds[v]) for v in range(len(Q))])

def search():
    if universal():
        return
    n = len(Q)
    s = Minisat22()
    V = lambda u,c:1+5*u+c
    act = lambda i:1+5*n+i
    for u in Q:
        for c in range(5):
            s.add_clause([V(u,d) for d in range(5) if d!=c])
        for a,b,c in combinations(range(5),3):
            s.add_clause([-V(u,a),-V(u,b),-V(u,c)])
    for u,v in Q.edges:
        for c in range(5):
            s.add_clause([-V(u,c),-V(v,c)])
    u,v = next(iter(Q.edges))
    for node,cs in ((u,(0,1)),(v,(2,3))):
        for c in cs:
            s.add_clause([V(node,c)])
    for i,(u,v) in enumerate(pairs):
        for c,d in combinations(range(5),2):
            s.add_clause([-act(i),-V(u,c),-V(u,d),-V(v,c),-V(v,d)])
    def attempt(req,budget):
        s.conf_budget(budget)
        ok = s.solve_limited(assumptions=[act(i) for i in sorted(req)])
        if ok is not True:
            return ok,None
        m = s.get_model()
        C = [sum(1<<c for c in range(5) if m[V(v,c)-1]>0) for v in range(n)]
        ov = record(C)
        good = {i for i,t in enumerate(ov) if t<=1}
        assert set(req)<=good
        return True,good
    everything = set(range(40))
    ok,_ = attempt(everything,20000)
    print("ICO simultaneous integer (5:2) SAT with budget:",ok,flush=True)
    if universal():
        return
    uncovered = np.ones((4,)*10,dtype=bool)
    rng = random.Random(731)
    hist = Counter()
    start = time.monotonic()
    for trial in range(5000):
        left = uncovered.ravel().nonzero()[0]
        if not len(left):
            print("ICO ALL COVERED by checked (5:2) colorings and symmetries; boxes:",
                  trial,"box-size histogram:",dict(hist),flush=True)
            return
        if time.monotonic()-start>160:
            break
        idx = int(left[rng.randrange(len(left))])
        digits = np.unravel_index(idx,uncovered.shape)
        seed = {4*j+int(d) for j,d in enumerate(digits)}
        ok,good = attempt(seed,30000)
        if ok is not True:
            print("ICO unresolved seed, SAT result and choices:",ok,tuple(map(int,digits)),flush=True)
            break
        todo = sorted(everything-good)
        rng.shuffle(todo)
        for i in todo:
            if i not in good:
                ok,better = attempt(good|{i},1200)
                if ok is True:
                    good = better
        hist[len(good)] += 1
        for p in perms:
            moved = {p[i] for i in good}
            axes = [[d for d in range(4) if 4*j+d in moved] for j in range(10)]
            uncovered[np.ix_(*axes)] = False
        if trial<5 or trial%25==0:
            print("ICO boxes, patterns left, profiles:",trial+1,int(uncovered.sum()),
                  len(profiles),flush=True)
            if universal():
                return
    print("ICO partial coverage:",4**10-int(uncovered.sum()),"of",4**10,
          "box-size histogram:",dict(hist),flush=True)
    universal()
search()
```
