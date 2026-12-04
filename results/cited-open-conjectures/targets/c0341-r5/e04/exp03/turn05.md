```python
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product
from operator import itemgetter
import networkx as nx
import numpy as np
from pysat.solvers import Glucose3

# Test the same join on the 92 non-C7 minimal cube pieces. Index each
# subdivision by its lengths in lexicographic order of the core edges.
core = nx.cubical_graph()
edges = sorted(tuple(sorted(e)) for e in core.edges())
ix = {e:i for i,e in enumerate(edges)}
def ei(u,v):
    return ix[tuple(sorted((u,v)))]

cycles = set()
for i,(u,v) in enumerate(edges):
    h = core.copy()
    h.remove_edge(u,v)
    for p in nx.all_simple_paths(h,u,v):
        cycles.add(tuple(sorted([i]+[ei(a,b) for a,b in zip(p,p[1:])])))
cycles = sorted(cycles,key=lambda c:(len(c),c))
autos = [itemgetter(*(ei(p[u],p[v]) for u,v in edges)) for p in
         nx.algorithms.isomorphism.GraphMatcher(core,core).isomorphisms_iter()]

minimal = set()
for base in product((1,2),repeat=len(edges)):
    if any(f(base)<base for f in autos):
        continue
    stab = [f for f in autos if f(base)==base]
    odd = [c for c in cycles if sum(base[i] for i in c)%2]
    @lru_cache(None)
    def visit(a):
        lens = [sum(a[i] for i in c) for c in odd]
        live = {i for c,L in zip(odd,lens) if L<=9 for i in c}
        if any(x!=y and i not in live for i,(x,y) in enumerate(zip(a,base))):
            return
        for c,L in zip(odd,lens):
            if L<9:
                for i in c:
                    visit(a[:i]+(a[i]+2,)+a[i+1:])
                return
        minimal.add(min(f(a) for f in stab))
    visit(base)
    visit.cache_clear()
print("cube edges",edges,"minimal vectors",len(minimal),flush=True)
assert len(minimal)==9043

# C7 differences on branch assignments, encoded as exact bitsets.
z = np.arange(7**(len(core)-1),dtype=np.int32)
labels = [np.zeros(len(z),dtype=np.int8)]
for _ in range(len(core)-1):
    labels.append((z%7).astype(np.int8))
    z //= 7
ok = {}
for i,(u,v) in enumerate(edges):
    delta = (labels[u]-labels[v])%7
    for L in {a[i] for a in minimal}:
        vals = [(L-2*t)%7 for t in range(L+1)]
        ok[i,L] = int.from_bytes(np.packbits(np.isin(delta,vals),bitorder="little").tobytes(),"little")
def maps(a):
    mask = ok[0,a[0]]
    for i in range(1,len(a)):
        mask &= ok[i,a[i]]
        if not mask:
            return False
    return True
bank = sorted(a for a in minimal if not maps(a))
print("non-C7 vectors",len(bank),flush=True)
assert len(bank)==92

emb = nx.check_planarity(core)[1]
seen = set()
faces = [emb.traverse_face(u,v,seen) for u in emb for v in emb[u] if (u,v) not in seen]
def piece(a):
    g = nx.empty_graph(len(core))
    inside = []
    for (u,v),L in zip(edges,a):
        j = len(g)
        vs = list(range(j,j+L-1))
        inside.append(vs)
        nx.add_path(g,[u,*vs,v])
    pairs = set()
    for f in faces:
        rim = list(f)
        for u,v in zip(f,f[1:]+f[:1]):
            rim.extend(inside[ei(u,v)])
        pairs.update(combinations(sorted(rim),2))
    return g,sorted(pairs)

def var(v,c):
    return 7*v+c+1
def clauses(g):
    for v in g:
        for cs in combinations(range(7),4):
            yield [-var(v,c) for c in cs]
        for cs in combinations(range(7),5):
            yield [var(v,c) for c in cs]
    for u,v in g.edges():
        for c in range(7):
            yield [-var(u,c),-var(v,c)]

def walk_dist(g,u):
    ds = {(u,0):0}
    q = deque(ds)
    while q:
        v,s = q.popleft()
        for w in g[v]:
            t = (w,1-s)
            if t not in ds:
                ds[t] = ds[v,s]+1
                q.append(t)
    return ds

def targets(g,pairs):
    ds = [walk_dist(g,u) for u in g]
    assert min(ds[u].get((u,1),99) for u in g)>=9
    return {(u,v):(max(0,(7-ds[u].get((v,1),99))//2),
                   min(3,ds[u].get((v,0),100)//2)) for u,v in pairs}

def all_extremes(g,bs):
    pending = {(u,v,D) for (u,v),ends in bs.items() for D in ends}
    misses = []
    calls = 0
    with Glucose3(bootstrap_with=list(clauses(g))) as sl:
        while pending:
            u,v,D = min(pending)
            B = (1<<(3-D))-1 | (((1<<D)-1)<<3)
            assumptions = [var(i,c) if (S>>c)&1 else -var(i,c)
                           for i,S in ((u,7),(v,B)) for c in range(7)]
            calls += 1
            if not sl.solve(assumptions=assumptions):
                misses.append((u,v,D))
                pending.remove((u,v,D))
                continue
            pos = set(sl.get_model())
            m = [sum(1<<c for c in range(7) if var(i,c) in pos) for i in g]
            assert all(t.bit_count()==3 for t in m)
            assert all(not(m[i]&m[j]) for i,j in g.edges())
            assert (m[u]&m[v]).bit_count()==3-D
            pending = {(i,j,d) for i,j,d in pending if (m[i]&m[j]).bit_count()!=3-d}
    return misses,calls

hist = Counter()
misses = []
left = right = calls = 0
for j,a in enumerate(bank):
    g,pairs = piece(a)
    bs = targets(g,pairs)
    bad,ncalls = all_extremes(g,bs)
    hist.update(bs.values())
    left += len(pairs)
    right += sum(lo==0 for lo,hi in bs.values())
    assert all(hi>=1 and hi>=lo for lo,hi in bs.values())
    misses.extend((j,a,u,v,bs[u,v],D) for u,v,D in bad)
    calls += ncalls
    if (j+1)%20==0 or j+1==len(bank):
        print("pieces",j+1,"left/right",left,right,"SAT calls",calls,
              "unattained path bounds",len(misses),flush=True)
print("bounds histogram",sorted(hist.items()))
print("misses (up to 25)",misses[:25])
if not misses:
    print("ordered cube joins certified",left*right)
```
