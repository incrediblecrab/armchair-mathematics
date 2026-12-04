```python
from collections import Counter
from itertools import combinations
from random import Random
from pysat.solvers import Solver

def build(ncells, shape, seed):
    rng = Random(seed)
    cells, slots = [], []
    for i in range(ncells):
        kind = "D" if i == 0 else rng.choice("DDDDSSO")
        k = 3 if kind == "O" else rng.randrange(4, 9)
        if i:
            if shape == "chain":
                j = len(slots) - 1
            elif shape == "breadth":
                j = 0
            else:
                j = rng.randrange(len(slots))
            parent, side = slots.pop(j)
            cells[parent][2][side] = i
        cells.append((kind, k, [None]*(k-1)))
        slots.extend((i, j) for j in range(k-1))

    nextv = 0
    polygons = []
    def walk(i):
        nonlocal nextv
        kind,k,kids = cells[i]
        vs = [nextv]
        for child in kids:
            if child is None:
                nextv += 1
            else:
                walk(child)
            vs.append(nextv)
        polygons.append((kind,vs))
    walk(0)
    k = nextv+1
    base = set()
    def edge(v,w):
        assert v != w
        return (min(v,w),max(v,w))
    for _,vs in polygons:
        base.update(edge(v,vs[j-1]) for j,v in enumerate(vs))
    chord_count = len(base)-k
    assert chord_count == ncells-1

    # No consecutive zero runs. A zero run only joins three successive
    # exposed vertices to one rim vertex when the first and last lack a chord.
    runs = [rng.randrange(1,5) for _ in range(k)]
    order = list(range(k))
    rng.shuffle(order)
    for i in order:
        if (rng.randrange(3)==0 and runs[i-1] and runs[(i+1)%k]
            and edge((i-1)%k,(i+1)%k) not in base):
            runs[i]=0
    assert sum(runs)>max(runs)+1

    h=k
    pairs=[]
    spokes=[set() for _ in range(3)]  # full, both common corners, one corner
    for kind,vs in polygons:
        z=len(vs)
        if kind=="O": continue
        if kind=="S":
            x=h;h+=1
            for mode in range(3):
                V=vs if mode==0 else vs[:3]
                spokes[mode].update(edge(x,v) for v in V)
            continue
        p,q=rng.choice([(p,q) for p,q in combinations(range(z),2) if 2<=q-p<=z-2])
        x,y=h,h+1;h+=2
        pairs.append((x,y))
        base.add(edge(x,y))
        arc=[set(range(p,q+1)),set(range(q,z))|set(range(p+1))]
        t=next(j for j in (p,q) if 0<j<z-1)
        other=q if t==p else p
        for j,hub in enumerate((x,y)):
            weak={t,next(s for s in (t-1,t+1) if s in arc[j])}
            for mode,U in enumerate((arc[j],weak|{other},weak)):
                spokes[mode].update(edge(hub,vs[v]) for v in U)
    assert spokes[2]<=spokes[1]<=spokes[0]

    m=sum(runs)
    base.update(edge(h+j,h+(j+1)%m) for j in range(m))
    pos=0
    for i,t in enumerate(runs):
        base.update(edge(i,h+(pos+j)%m) for j in range(t+1))
        pos+=t
    graphs=[]
    for F in spokes:
        N=[set() for _ in range(h+m)]
        for v,w in base|F:
            N[v].add(w);N[w].add(v)
        graphs.append(N)
    N=graphs[0]
    assert len(base|spokes[0])==3*len(N)-3-m
    triangles=sum(len(N[v]&N[w]) for v,w in base|spokes[0])//3
    assert triangles==2*len(N)-2-m
    assert all(len(U)>=3 for U in N)
    assert all(len(N[i]&set(range(k,h)))<=1 for i in range(k,h))
    return graphs,pairs,k,h,m,runs.count(0)

def solve(N,demand):
    C=[]
    def v(i,c):return 4*i+c+1
    for i,U in enumerate(N):
        C.append([v(i,c) for c in range(4)])
        C.extend([-v(i,c),-v(i,d)] for c,d in combinations(range(4),2))
        for bad in combinations(range(4),demand[i]-1):
            C.append([v(j,c) for j in sorted(U) for c in range(4) if c not in bad])
    with Solver(name='g4',bootstrap_with=C) as S:
        assert S.solve()
        model=set(S.get_model())
    return tuple(next(c for c in range(4) if v(i,c) in model) for i in range(len(N)))

sizes=[];ps=[];zero=[];models=Counter();partner=Counter();removed=[]
for z in (2,4,8,16,40,96):
    for si,shape in enumerate(("chain","breadth","mixed")):
        for j in range(2):
            graphs,pairs,k,h,m,nzero=build(z,shape,48073+100*z+11*si+j)
            F=graphs[0]
            demand=[min(3,len(U)) for U in F]
            sizes.append(len(F));ps.append(len(pairs));zero.append(nzero)
            removed.append(sum(len(a)-len(b) for a,b in zip(F,graphs[2]))//2)
            for mode,N in enumerate(graphs):
                f=solve(N,demand)
                assert all(len({f[t] for t in U})>=d for U,d in zip(N,demand))
                deficit=sum(max(0,d-len({f[t] for t in U})) for U,d in zip(F,demand))
                assert deficit==0
                models[mode]+=1
                partner[mode]+=sum(len({f[t] for t in F[x] if t!=y})<3
                                   for a,b in pairs for x,y in ((a,b),(b,a)))
    print("cells",z,"six disks: order",min(sizes[-6:]),max(sizes[-6:]),
          "hidden edges",min(ps[-6:]),max(ps[-6:]),flush=True)
print("disks",len(sizes),"orders",min(sizes),max(sizes),"matching sizes",min(ps),max(ps),
      "zero-run range",min(zero),max(zero),"omitted real spokes in corner test",min(removed),max(removed))
print("verified zero-deficit models by full/both-corners/one-corner:",dict(models))
print("hub occurrences actually needing their partner's color in ORIGINAL neighborhood:",dict(partner))
```
