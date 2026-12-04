```python
from itertools import product, combinations
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random
from time import monotonic
from pysat.solvers import Solver

start = monotonic()

def graph(m, cells, ks):
    # Core perimeter 0..m-1, then hub vertices in marked-cell order,
    # then the rim starting at the first spoke of vertex 0.
    assert len(ks) == m and sum(ks) >= 3
    faces = []
    hubs = []
    for q, marked in cells:
        if marked:
            h = m + len(hubs)
            hubs.append(h)
            faces.extend((h,a,b) for a,b in zip(q, q[1:]+q[:1]))
        else:
            assert len(q) == 3
            faces.append(tuple(q))
    corefaces = list(faces)
    base = m+len(hubs)
    L = sum(ks)
    r = lambda j: base+j%L
    j = 0
    for u,k in enumerate(ks):
        for _ in range(k):
            faces.append((u,r(j),r(j+1)))
            j += 1
        faces.append(((u+1)%m,u,r(j)))
    return base+L, faces, corefaces, hubs, list(range(base,base+L))

def checkdisk(n, faces, boundary):
    # Check the supplied embedding, not just abstract planarity: an
    # oriented connected triangulated surface, one boundary, Euler char 1.
    adj = [set() for _ in range(n)]
    link = [defaultdict(set) for _ in range(n)]
    darts = Counter()
    triangles = set()
    for a,b,c in faces:
        assert len({a,b,c}) == 3
        f = tuple(sorted((a,b,c)))
        assert f not in triangles
        triangles.add(f)
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            darts[x,y] += 1
            adj[x].add(y); adj[y].add(x)
            link[x][y].add(z); link[x][z].add(y)
    assert max(darts.values()) == 1
    bd = set(zip(boundary,boundary[1:]+boundary[:1]))
    assert {(a,b) for a,b in darts if (b,a) not in darts} == bd
    assert n-sum(map(len,adj))//2+len(faces) == 1
    bs = set(boundary)
    for v,l in enumerate(link):
        degrees = Counter(map(len,l.values()))
        assert degrees == ({1:2,2:len(l)-2} if v in bs else {2:len(l)})
        stack = [next(iter(l))]
        reached = set(stack)
        while stack:
            for w in l[stack.pop()]:
                if w not in reached:
                    reached.add(w); stack.append(w)
        assert reached == adj[v]
    stack = [0]; reached = {0}
    while stack:
        for w in adj[stack.pop()]:
            if w not in reached:
                reached.add(w); stack.append(w)
    assert len(reached) == n
    return adj,triangles

def checked(m,cells,ks):
    n,fs,cf,hs,rim = graph(m,cells,ks)
    adj,tri = checkdisk(n,fs,rim)
    core,_ = checkdisk(rim[0],cf,list(range(m)))
    assert all(not(set(hs)&adj[h]) for h in hs)
    assert all(adj[r]&set(rim)=={rim[(i-1)%len(rim)],rim[(i+1)%len(rim)]}
               for i,r in enumerate(rim))
    assert all(core[v] == {w for w in adj[v] if w<rim[0]} for v in range(rim[0]))
    # The perimeter is a cycle and each remaining core vertex has >=3
    # distinct neighbors on it, hence deletion of any one vertex leaves
    # the peeled core connected.
    assert all(len(core[h]&set(range(m)))>=3 for h in hs)
    outer = {tuple(sorted(rim))} if len(rim)==3 else set()
    bare = all((u,v,w) in tri or (u,v,w) in outer
               for u in range(n) for v in adj[u] if u<v for w in adj[u]&adj[v] if v<w)
    return adj,bare

def solve(adj):
    # A vertex seeing <d colors is precisely one whose entire open
    # neighborhood takes its colors in some (d-1)-subset of the palette.
    x = lambda v,c: 1+4*v+c
    clauses = []
    for v,nb in enumerate(adj):
        clauses.append([x(v,c) for c in range(4)])
        clauses.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        d = min(3,len(nb))
        if d:
            for bad in combinations(range(4),d-1):
                clauses.append([x(w,c) for w in sorted(nb) for c in range(4) if c not in bad])
    with Solver(name='g3', bootstrap_with=clauses) as s:
        if not s.solve(): return None
        pos = set(v for v in s.get_model() if v>0)
    colors = [next(c for c in range(4) if x(v,c) in pos) for v in range(len(adj))]
    supplies = [len({colors[w] for w in nb}) for nb in adj]
    assert sum(max(0,min(3,len(nb))-a) for nb,a in zip(adj,supplies)) == 0
    return ''.join(map(str,colors)), ''.join(map(str,supplies))

def examine(m,cells,ks):
    adj,bare = checked(m,cells,ks)
    cert = solve(adj)
    if cert is None:
        from pysat.formula import WCNF
        from pysat.examples.rc2 import RC2
        n=len(adj); f=WCNF()
        x=lambda v,c: 1+4*v+c
        for v,nb in enumerate(adj):
            f.append([x(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): f.append([-x(v,a),-x(v,b)])
            for k in range(1,min(3,len(nb))+1):
                z=1+4*n+3*v+k-1
                f.append([z],weight=1)
                for bad in combinations(range(4),k-1):
                    f.append([-z]+[x(w,c) for w in nb for c in range(4) if c not in bad])
        with RC2(f) as opt:
            opt.compute()
            print("EXCEPTION D*",opt.cost,"bare",bare,"m, cells, ks",m,cells,ks,flush=True)
        raise SystemExit
    return bare,cert

# Central quadrilateral hub adjacent by shared link edges to four
# quadrilateral hub faces; the five hubs themselves are independent.
m=12
cells=[([0,3,6,9],True)]+[([(3*j+i)%12 for i in range(4)],True) for j in range(4)]
count=Counter(); explicit=None
for ks in product(range(2),repeat=m):
    if sum(ks)<4: continue
    bare,cert=examine(m,cells,ks)
    count[sum(ks),bare]+=1
    if ks==(0,0,1)*4: explicit=(bare,cert)
print("five-hub star binary rim words: L, bare D*=0, other D*=0",
      [(L,count[L,True],count[L,False]) for L in range(4,13)],flush=True)
print("star k=(001)^4, bare, (colors, original neighborhood counts)",explicit,flush=True)

# Unbounded-depth shape generator with ordinary triangular cells mixed in.
# Every new cell is attached across a directed current perimeter edge.
def manycells(seed,hgoal):
    rng=Random(seed)
    q=list(range(rng.randrange(4,9)))
    live=list(zip(q,q[1:]+q[:1]))
    faces=[(q,True)]; fresh=len(q); h=1
    while h<hgoal:
        j=rng.randrange(len(live))
        a,b=live[j]
        marked=rng.randrange(4)!=0
        length=rng.randrange(4,9) if marked else 3
        side=[a]+list(range(fresh,fresh+length-2))+[b]
        fresh+=length-2; h+=marked
        faces.append((side,marked))
        live[j:j+1]=list(zip(side,side[1:]))
    vmap={a:i for i,(a,b) in enumerate(live)}
    assert len(vmap)==fresh
    cells=[([vmap[a] for a in q],h) for q,h in faces]
    # Start with all-positive runs, then introduce zero-runs without
    # creating any triangle across a dissection chord.
    m=fresh
    ks=[rng.choice([1,1,1,2,3,6]) for _ in range(m)]
    chords={(min(x,y),max(x,y)) for q,_ in cells for x,y in zip(q,q[1:]+q[:1])
            if (x-y)%m not in (1,m-1)}
    order=list(range(m)); rng.shuffle(order)
    for u in order[:2*m//3]:
        old=ks[u]; ks[u]=0
        pref=[0]
        for k in ks: pref.append(pref[-1]+k)
        if any(pref[b]-pref[a+1]==0 or pref[m]-pref[b+1]+pref[a]==0 for a,b in chords):
            ks[u]=old
    return m,cells,tuple(ks)

for h,trials in [(3,20),(5,20),(10,20),(25,12),(50,6),(100,3)]:
    orders=[]; zero=[]; nonbare=0
    for j in range(trials):
        m,cells,ks=manycells(10000*h+j,h)
        bare,cert=examine(m,cells,ks)
        nonbare+=not bare
        orders.append(len(cert[0])); zero.append(ks.count(0))
    print("mixed dissection hubs",h,"tested",trials,"nonbare",nonbare,"D*>0",0,
          "orders",(min(orders),max(orders)),"zero runs",(min(zero),max(zero)),flush=True)
print("seconds",round(monotonic()-start,2))
```
