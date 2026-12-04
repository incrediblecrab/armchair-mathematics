```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import networkx as nx
import numpy as np
from pysat.solvers import Glucose3

# Enlarge the join bank to every parity-minimal qualifying prism subdivision
# that fails to map to C7, without assuming the ten length vectors are known.
edges = [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)]
ix = {e:i for i,e in enumerate(edges)}
def ei(u,v):
    return ix[tuple(sorted((u,v)))]

core = nx.Graph(edges)
cycles = set()
for i,(u,v) in enumerate(edges):
    h = core.copy()
    h.remove_edge(u,v)
    for p in nx.all_simple_paths(h,u,v):
        cycles.add(tuple(sorted([i]+[ei(a,b) for a,b in zip(p,p[1:])])))
cycles = sorted(cycles,key=lambda c:(len(c),c))
perms = [tuple(ei(p[u],p[v]) for u,v in edges) for p in
         nx.algorithms.isomorphism.GraphMatcher(core,core).isomorphisms_iter()]
def canonical(a):
    return min(tuple(a[i] for i in p) for p in perms)

minimal = set()
for base in product((1,2),repeat=9):
    if base != canonical(base):
        continue
    odd = [c for c in cycles if sum(base[i] for i in c)%2]
    @lru_cache(None)
    def visit(a):
        sums = [sum(a[i] for i in c) for c in odd]
        live = {i for c,s in zip(odd,sums) if s<=9 for i in c}
        if any(x!=y and i not in live for i,(x,y) in enumerate(zip(a,base))):
            return
        for c,s in zip(odd,sums):
            if s<9:
                for i in c:
                    visit(a[:i]+(a[i]+2,)+a[i+1:])
                return
        minimal.add(canonical(a))
    visit(base)
    visit.cache_clear()

# Exact C7 test on all 7^5 branch assignments fixing branch 0 at residue 0.
labels = np.array([(0,)+s for s in product(range(7),repeat=5)],dtype=np.int8).T
ok = {}
for i,(u,v) in enumerate(edges):
    for L in {a[i] for a in minimal}:
        vals = [(L-2*t)%7 for t in range(L+1)]
        bits = np.isin((labels[u]-labels[v])%7,vals)
        ok[i,L] = int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")
def maps(a):
    z = ok[0,a[0]]
    for i in range(1,9):
        z &= ok[i,a[i]]
    return bool(z)
bank = sorted(a for a in minimal if not maps(a))
print("minimal prism orbits",len(minimal),"non-C7 bank",len(bank),flush=True)
assert (len(minimal),len(bank)) == (2098,10)

faces = [(0,1,2),(3,4,5),(0,1,4,3),(0,2,5,3),(1,2,5,4)]
def piece(a):
    g = nx.empty_graph(6)
    interior = []
    for (u,v),L in zip(edges,a):
        j = len(g)
        ints = list(range(j,j+L-1))
        interior.append(ints)
        nx.add_path(g,[u,*ints,v])
    pairs = set()
    for f in faces:
        rim = list(f)
        for u,v in zip(f,f[1:]+f[:1]):
            rim.extend(interior[ei(u,v)])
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
def attained(sl,g,u,v,D):
    A = {0,1,2}
    B = set(range(3-D)) | set(range(3,3+D))
    fixed = [var(i,c) if c in S else -var(i,c)
             for i,S in ((u,A),(v,B)) for c in range(7)]
    if not sl.solve(assumptions=fixed):
        return False
    pos = set(sl.get_model())
    m = [sum(1<<c for c in range(7) if var(i,c) in pos) for i in g]
    assert all(t.bit_count()==3 for t in m)
    assert all(not(m[i]&m[j]) for i,j in g.edges())
    assert (m[u]&m[v]).bit_count()==3-D
    return True

# The shortest even/odd terminal paths give rational upper/lower bounds
# on D. An integral coloring attaining a bound certifies that LP extremum.
Ltotal = Rtotal = 0
miss = []
ranges = Counter()
for idx,a in enumerate(bank):
    g,pairs = piece(a)
    right = 0
    with Glucose3(bootstrap_with=list(clauses(g))) as sl:
        for u,v in pairs:
            lens = [len(p)-1 for p in nx.all_simple_paths(g,u,v)]
            odd = min((l for l in lens if l%2),default=99)
            even = min((l for l in lens if l%2==0),default=100)
            lo,hi = max(0,(7-odd)//2),min(3,even//2)
            assert lo<=hi and hi>=1
            right += int(odd>=7)
            gotlo = attained(sl,g,u,v,lo)
            gothi = gotlo if lo==hi else attained(sl,g,u,v,hi)
            if gotlo and gothi:
                ranges[lo,hi] += 1
            else:
                miss.append((idx,u,v,lo,hi,gotlo,gothi))
    Ltotal += len(pairs)
    Rtotal += right
    print(idx,a,"n",len(g),"left/right",len(pairs),right,flush=True)
print("exact ranges certified at both path bounds",sorted(ranges.items()))
print("pairs needing rational LP",len(miss),"first 30",miss[:30])
print("bank left/right/ordered joins",Ltotal,Rtotal,Ltotal*Rtotal)
```
