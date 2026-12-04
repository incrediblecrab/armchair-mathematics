```python
from collections import Counter, deque
from itertools import combinations, product
from operator import itemgetter
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Glucose3

# Same two-terminal join, on the remaining non-C7 bank: the octahedron.
start = monotonic()
core = nx.octahedral_graph()
edges = sorted(tuple(sorted(e)) for e in core.edges())
m = len(edges)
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
for base in product((1,2),repeat=m):
    if any(f(base)<base for f in autos):
        continue
    stab = [f for f in autos if f(base)==base]
    cs,ds = [],[]
    for c in cycles:
        L = sum(base[i] for i in c)
        if L%2 and L<9:
            cs.append(c)
            ds.append((9-L)//2)
    inc = [sum(1<<j for j,c in enumerate(cs) if i in c) for i in range(m)]
    a = list(base)
    def visit(t,b1,b2,b3,locked):
        # t,b1,b2,b3 index constraints at equality or short by 1,2,3 increments.
        active = t|b1|b2|b3
        if any(a[i]>base[i] and not inc[i]&active for i in range(m)):
            return
        need = b3 or b2 or b1
        if not need:
            minimal.add(min(f(a) for f in stab))
            return
        c = cs[(need & -need).bit_length()-1]
        for i in c:
            bit = 1<<i
            if locked & bit:
                continue
            z = inc[i]
            a[i] += 2
            visit((t & ~z)|(b1 & z), (b1 & ~z)|(b2 & z),
                  (b2 & ~z)|(b3 & z), b3 & ~z, locked)
            a[i] -= 2
            # Partition descendants by their first still-incremented edge in c.
            locked |= bit
    visit(0,*(sum(1<<j for j,d in enumerate(ds) if d==r) for r in (1,2,3)),0)
assert len(minimal)==29964, len(minimal)

labels = np.array([(0,)+s for s in product(range(7),repeat=5)],dtype=np.int8).T
ok = {}
for i,(u,v) in enumerate(edges):
    delta = (labels[u]-labels[v])%7
    for L in {a[i] for a in minimal}:
        bits = np.isin(delta,[(L-2*t)%7 for t in range(L+1)])
        ok[i,L] = int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")
def maps(a):
    mask = ok[0,a[0]]
    for i in range(1,m):
        mask &= ok[i,a[i]]
        if not mask:
            return False
    return True
bank = sorted(a for a in minimal if not maps(a))
assert len(bank)==754, len(bank)
print("core edges",edges,"minimal/non-C7",len(minimal),len(bank),
      "elapsed",round(monotonic()-start,1),flush=True)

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

def distances(g,u):
    ds = [100]*(2*len(g))
    ds[2*u] = 0
    q = deque([2*u])
    while q:
        v = q.popleft()
        for w in g[v//2]:
            t = 2*w+1-(v%2)
            if ds[t]==100:
                ds[t] = ds[v]+1
                q.append(t)
    return ds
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
def fix(i,S):
    return [var(i,c) if (S>>c)&1 else -var(i,c) for c in range(7)]

hist = Counter()
misses = []
left = right = calls = done = 0
for j,a in enumerate(bank):
    g,pairs = piece(a)
    ds = [distances(g,u) for u in g]
    assert min(ds[u][2*u+1] for u in g)>=9
    bounds = {(u,v):(max(0,(7-ds[u][2*v+1])//2),min(3,ds[u][2*v]//2)) for u,v in pairs}
    assert all(hi>=1 and hi>=lo for lo,hi in bounds.values())
    pending = {(u,v,D) for (u,v),ends in bounds.items() for D in ends}
    with Glucose3(bootstrap_with=list(clauses(g))) as sl:
        while pending:
            u,v,D = min(pending)
            B = (1<<(3-D))-1 | (((1<<D)-1)<<3)
            calls += 1
            if not sl.solve(assumptions=fix(u,7)+fix(v,B)):
                misses.append((j,a,u,v,bounds[u,v],D))
                pending.remove((u,v,D))
                continue
            pos = set(sl.get_model())
            ms = [sum(1<<c for c in range(7) if var(i,c) in pos) for i in g]
            assert all(t.bit_count()==3 for t in ms)
            assert all(not(ms[i]&ms[k]) for i,k in g.edges())
            assert (ms[u]&ms[v]).bit_count()==3-D
            pending = {(i,k,d) for i,k,d in pending if (ms[i]&ms[k]).bit_count()!=3-d}
    hist.update(bounds.values())
    left += len(pairs)
    right += sum(lo==0 for lo,hi in bounds.values())
    done = j+1
    if done%100==0 or done==len(bank):
        print("done",done,"elapsed",round(monotonic()-start,1),"left/right",left,right,
              "unattained",len(misses),flush=True)
    if monotonic()-start>273:
        break
print("final pieces",done,"SAT calls",calls,"left/right",left,right,
      "path bounds histogram",sorted(hist.items()))
print("unattained count",len(misses),"first 20",misses[:20])
if not misses:
    print("ordered joins within screened octahedral bank",left*right)
```
