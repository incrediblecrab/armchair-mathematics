```python
from itertools import combinations
from collections import Counter, defaultdict
from random import Random
from time import monotonic
from pysat.solvers import Solver

clock = monotonic()

def manycells(seed, target):
    rng = Random(seed)
    q = list(range(rng.randrange(4, 9)))
    live = list(zip(q, q[1:]+q[:1]))
    cells = [(q, True)]
    fresh, hubs = len(q), 1
    while hubs < target:
        j = rng.randrange(len(live))
        a,b = live[j]
        marked = rng.randrange(4) != 0
        length = rng.randrange(4,9) if marked else 3
        side = [a]+list(range(fresh,fresh+length-2))+[b]
        fresh += length-2
        hubs += marked
        cells.append((side,marked))
        live[j:j+1] = list(zip(side,side[1:]))
    vmap = {a:i for i,(a,b) in enumerate(live)}
    assert len(vmap) == fresh
    cells = [([vmap[a] for a in q],marked) for q,marked in cells]
    m = fresh
    ks = [rng.choice([1,1,1,2,3,6]) for _ in range(m)]
    chords = {(min(a,b),max(a,b)) for q,_ in cells for a,b in zip(q,q[1:]+q[:1])
              if (a-b)%m not in (1,m-1)}
    order = list(range(m))
    rng.shuffle(order)
    for u in order[:2*m//3]:
        old = ks[u]
        ks[u] = 0
        pref = [0]
        for k in ks: pref.append(pref[-1]+k)
        if (sum(k>0 for k in ks)<3 or pref[-1]<4 or
            any(pref[b]==pref[a+1] or pref[-1]-pref[b+1]+pref[a]==0 for a,b in chords)):
            ks[u] = old
    return m,cells,tuple(ks)

def checkdisk(n, faces, boundary):
    adj = [set() for _ in range(n)]
    link = [defaultdict(set) for _ in range(n)]
    darts, triangles = set(),set()
    for a,b,c in faces:
        tri = tuple(sorted((a,b,c)))
        assert a!=b and a!=c and b!=c and tri not in triangles
        triangles.add(tri)
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            assert (x,y) not in darts
            darts.add((x,y))
            adj[x].add(y); adj[y].add(x)
            link[x][y].add(z); link[x][z].add(y)
    assert {(a,b) for a,b in darts if (b,a) not in darts} == set(zip(boundary,boundary[1:]+boundary[:1]))
    assert n-sum(map(len,adj))//2+len(faces)==1
    def connected(graph, first):
        stack = [first]
        seen = {first}
        while stack:
            for w in graph[stack.pop()]:
                if w not in seen:
                    seen.add(w); stack.append(w)
        return seen
    assert len(connected(adj,0))==n
    bs = set(boundary)
    for v,l in enumerate(link):
        assert len(l)>=2
        expected = [1,1]+[2]*(len(l)-2) if v in bs else [2]*len(l)
        assert sorted(map(len,l.values()))==expected
        assert connected(l,next(iter(l)))==adj[v]
    return adj,triangles

def disk(m,cells,ks):
    assert len(ks)==m and sum(ks)>=4
    fs,hs = [],[]
    for q,marked in cells:
        if marked:
            h = m+len(hs); hs.append(h)
            fs.extend((h,a,b) for a,b in zip(q,q[1:]+q[:1]))
        else:
            assert len(q)==3
            fs.append(tuple(q))
    base,L = m+len(hs),sum(ks)
    core,_ = checkdisk(base,fs,list(range(m)))
    rim = list(range(base,base+L))
    r = lambda j: rim[j%L]
    j = 0
    for u,k in enumerate(ks):
        for _ in range(k):
            fs.append((u,r(j),r(j+1))); j+=1
        fs.append(((u+1)%m,u,r(j)))
    adj,triangles = checkdisk(base+L,fs,rim)
    rs,per = set(rim),set(range(m))
    assert all(adj[v]-rs==core[v] for v in range(base))
    assert all(adj[r(i)]&rs=={r(i-1),r(i+1)} for i in range(L))
    assert all(adj[h]<=per and len(adj[h])>=4 for h in hs)
    assert all((u+1)%m in core[u] for u in per)
    # This cycle plus the >=4 perimeter neighbors per hub certifies
    # 2-connectivity without relying on the triangulated embedding.
    assert all((u,v,w) in triangles for u in range(len(adj)) for v in adj[u] if u<v
               for w in adj[u]&adj[v] if v<w)
    return adj

def certificate(adj):
    n = len(adj)
    x = lambda v,c: 1+4*v+c
    clauses = []
    for v,nb in enumerate(adj):
        clauses.append([x(v,c) for c in range(4)])
        clauses.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        d = min(3,len(nb))
        if d:
            for bad in combinations(range(4),d-1):
                clauses.append([x(w,c) for w in sorted(nb) for c in range(4) if c not in bad])
    with Solver(name='g3',bootstrap_with=clauses) as s:
        if not s.solve(): return None
        pos = set(y for y in s.get_model() if y>0)
    colors = [next(c for c in range(4) if x(v,c) in pos) for v in range(n)]
    supplies = [len({colors[w] for w in nb}) for nb in adj]
    assert sum(max(0,min(3,len(nb))-a) for nb,a in zip(adj,supplies))==0
    return colors,supplies

def optimum(adj):
    from pysat.formula import WCNF
    from pysat.examples.rc2 import RC2
    n = len(adj); f = WCNF()
    x = lambda v,c: 1+4*v+c
    for v,nb in enumerate(adj):
        f.append([x(v,c) for c in range(4)])
        for a,b in combinations(range(4),2): f.append([-x(v,a),-x(v,b)])
        for k in range(1,min(3,len(nb))+1):
            z = 4*n+3*v+k
            f.append([z],weight=1)
            for bad in combinations(range(4),k-1):
                f.append([-z]+[x(w,c) for w in nb for c in range(4) if c not in bad])
    with RC2(f) as opt:
        opt.compute()
        return opt.cost

# Regression for the failed embedding check: an unmarked triangular
# ear really has a two-vertex link with zero degree-two link vertices.
ear,_ = checkdisk(3,[(0,1,2)],[0,1,2])
assert all(len(nb)==2 for nb in ear)

total = 0
for h,trials in [(3,20),(5,20),(10,20),(25,12),(50,6),(100,3)]:
    orders,zero,ordinary = [],[],[]
    for j in range(trials):
        seed = 10000*h+j
        m,cells,ks = manycells(seed,h)
        adj = disk(m,cells,ks)
        cert = certificate(adj)
        if cert is None:
            print("COUNTEREXAMPLE candidate: hubs, seed, m, cells, ks",h,seed,m,cells,ks,flush=True)
            print("original open-neighborhood D*",optimum(adj),flush=True)
            raise SystemExit
        total += 1
        orders.append(len(adj)); zero.append(ks.count(0))
        ordinary.append(sum(not marked for _,marked in cells))
        if h==3 and j==0:
            print("explicit mixed instance",m,cells,ks,"colors","".join(map(str,cert[0])),
                  "original supplies","".join(map(str,cert[1])),flush=True)
    print("hubs",h,"bare disks with certified D*=0",trials,
          "orders",(min(orders),max(orders)),"zero runs",(min(zero),max(zero)),
          "ordinary triangles",(min(ordinary),max(ordinary)),flush=True)
print("total",total,"seconds",round(monotonic()-clock,2))
```
