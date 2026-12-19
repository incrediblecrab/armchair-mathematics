```python
from collections import Counter
from itertools import combinations, product
from math import perm
from pysat.solvers import Solver

C = range(4)
patterns = [(0,0,0), (0,0,1), (0,1,0), (0,1,1), (0,1,2)]
weight = {p: perm(4, len(set(p))) for p in patterns}

def canon(w):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in w)

def face_edges(f):
    return {tuple(sorted(e)) for e in combinations(f, 2)}

def neighbors(n, edges):
    adj = [set() for _ in range(n)]
    for u,v in edges:
        assert u != v
        adj[u].add(v)
        adj[v].add(u)
    return adj

def masks(adj, col):
    bits = [1 << x for x in col]
    out = []
    for ns in adj:
        m = 0
        for u in ns:
            m |= bits[u]
        out.append(m)
    return out

def shore(face_text, omitted):
    names = face_text.split()
    faces = [tuple(int(x,16) for x in s) for s in names]
    marks = [f for s,f in zip(names,faces) if s not in omitted.split()]
    n = 1 + max(map(max,faces))
    edges = set.union(*(face_edges(f) for f in faces))
    for j,f in enumerate(marks,n):
        edges.update((u,j) for u in f)
    adj = neighbors(n+len(marks), edges)
    neq = neighbors(n, set.union(*(face_edges(f) for f in marks)))
    order = []
    while len(order) < n:
        order.append(max(set(range(n))-set(order), key=lambda v:
                         (len(neq[v].intersection(order)),len(neq[v]),-v)))
    tables = [{}, {}]
    col = [-1]*n

    def visit(k):
        if k < n:
            v = order[k]
            forbidden = {col[u] for u in neq[v]}
            for x in C:
                if x not in forbidden:
                    col[v] = x
                    visit(k+1)
            col[v] = -1
            return
        # A guard requires a rainbow face. Its missing fourth color makes
        # every corner see three, and changes no noncorner's neighborhood.
        full = tuple(col) + tuple(6-sum(col[u] for u in f) for f in marks)
        m = masks(adj,full)
        if any(m[v].bit_count() < min(3,len(adj[v])) for v in range(8,len(adj))):
            return
        for t,ix in zip(tables, ((3,2,1,0,4,5,6,7),(4,5,6,7,3,2,1,0))):
            a,b = tuple(col[v] for v in ix[:4]),tuple(col[v] for v in ix[4:])
            profiles = t.setdefault(a,{}).setdefault(b,{})
            profiles.setdefault(tuple(m[v] for v in ix),full)
    visit(0)
    words = [a[::-1]+b for a,bs in tables[0].items() for b in bs]
    print("shore: labeled path words, color orbits, exact normal-form profiles:",
          len(words),len(set(map(canon,words))),
          sum(len(ps) for bs in tables[0].values() for ps in bs.values()),flush=True)
    return edges,len(adj),tables

L = shore("019 089 126 167 179 236 345 356 789","089 789")
R = shore("01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab","01c 1bc")
tiles = [L,L,R,R]
labels = ["L+","L-","R+","R-"]
central = (0,4,8)
central_edges = face_edges(central)
spoke_edges = {(4*i+k,4*i+k+1) for i in range(3) for k in range(3)}

def build(layout, guard):
    used = Counter()
    maps = []
    n = 12
    for i,t in enumerate(layout):
        j = (i+1)%3
        edges,size,_ = tiles[t]
        path = [4*i+k for k in (3,2,1,0)] + [4*j+k for k in range(4)]
        mp = (path[::-1] if t%2 else path) + list(range(n,n+size-8))
        n += size-8
        maps.append(mp)
        used.update(tuple(sorted((mp[u],mp[v]))) for u,v in edges)
    if {e for e,count in used.items() if count>1} != spoke_edges:
        return None
    assert all(used[e]==2 for e in spoke_edges) and central_edges <= used.keys()
    edges = set(used) | central_edges
    if guard:
        edges.update((v,n) for v in central)
        n += 1
    return neighbors(n,edges),maps

def join(layout,guard,adj,maps):
    T,U,V = [tiles[t][2][t%2] for t in layout]
    threshold = [min(3,len(ns)) for ns in adj]
    counts = Counter()
    witnesses = {}
    for a,abs_ in T.items():
        if a[0] != 0:
            continue
        for b,ab in abs_.items():
            for c,bc in U.get(b,{}).items():
                ca = V.get(c,{}).get(a)
                p = (a[0],b[0],c[0])
                if not ca or p not in weight or (guard and len(set(p))<3):
                    continue
                extra = [(1<<p[(i+1)%3]) | (1<<p[(i-1)%3]) for i in range(3)]
                if guard:
                    extra = [x | (1<<(6-sum(p))) for x in extra]
                for profiles in product(ab.items(),bc.items(),ca.items()):
                    m = [pr[0] for pr in profiles]
                    if any((m[i][k] | m[(i-1)%3][4+k] | (extra[i] if k==0 else 0)
                            ).bit_count() < threshold[4*i+k]
                           for i in range(3) for k in range(4)):
                        continue
                    counts[p] += 1  # count a labeled 12-vertex trace only once
                    if p not in witnesses:
                        col = [-1]*len(adj)
                        for mp,(_,local) in zip(maps,profiles):
                            for v,x in zip(mp,local):
                                assert col[v] in (-1,x)
                                col[v] = x
                        if guard:
                            col[-1] = 6-sum(p)
                        assert -1 not in col
                        assert all(x.bit_count()>=t for x,t in zip(masks(adj,col),threshold))
                        witnesses[p] = tuple(col)
                    break
    return counts,witnesses

def unrestricted_projection(adj):
    def x(v,k): return 4*v+k+1
    cnf = []
    for v,ns in enumerate(adj):
        cnf.append([x(v,k) for k in C])
        cnf.extend([-x(v,i),-x(v,j)] for i,j in combinations(C,2))
        t = min(len(ns),3)
        if t:
            for S in combinations(C,t-1):
                cnf.append([x(u,k) for u in ns for k in C if k not in S])
    with Solver(name="g4",bootstrap_with=cnf) as solver:
        return {p for p in patterns if solver.solve(
            assumptions=[x(v,k) for v,k in zip(central,p)])}

hist = Counter()
extrema = {}
rejected = Counter()
zeros = []
for layout in product(range(4),repeat=3):
    name = ",".join(labels[t] for t in layout)
    for guard in (False,True):
        g = build(layout,guard)
        if g is None:
            rejected[guard] += 1
            continue
        adj,maps = g
        counts,wit = join(layout,guard,adj,maps)
        sat = unrestricted_projection(adj)
        assert sat == set(counts), (name,guard,sat,counts)
        central_words = sum(weight[p] for p in counts)
        spoke_words = sum(weight[p]*v for p,v in counts.items())
        hist[guard,tuple(sorted(counts)),central_words,spoke_words] += 1
        if not counts:
            zeros.append((name,guard))
        else:
            row = (spoke_words,name,len(adj),"".join(map(str,next(iter(wit.values())))))
            extrema.setdefault(guard,[]).append(row)
print("rejected (unintended identifications):",dict(rejected))
print("guard, central representatives, #labeled central words, #labeled 12-vertex traces: #layouts")
for key,n in sorted(hist.items()):
    print(key,":",n)
for g,rows in extrema.items():
    print("guard",g,"min and max (traces, layout, order, checked coloring):",min(rows),max(rows))
print("unrestricted zeros:",zeros)
```
