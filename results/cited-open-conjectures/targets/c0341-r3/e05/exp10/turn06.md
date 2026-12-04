```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b
def ids(m): return [b.bit_length()-1 for b in bits(m)]
F = [f for f in it.combinations(range(12),3) if all(G.has_edge(*e) for e in it.combinations(f,2))]
B = [sum(1<<ix[e] for e in it.combinations(f,2)) for f in F]
D = nx.Graph()
for i,j in it.combinations(range(20),2):
    if B[i]&B[j]: D.add_edge(i,j)
def seam(i,j):
    p = nx.shortest_path(D,i,j)
    return sum(B[a]&B[b] for a,b in zip(p,p[1:]))
sf = [i for i,b in enumerate(B) if sum(L[j] for j in ids(b))==7]
cases = [(f,(seam(*f),)) for f in it.combinations(range(20),2) if not B[f[0]]&B[f[1]]]
cases += [(f,(seam(f[0],f[2]),seam(f[1],f[2]))) for f in it.combinations(sf,3)
          if len(set().union(*(set(F[i]) for i in f)))==9]

def actual_short(seams):
    d = 2**len(seams)
    adj = [[] for _ in range(12*d)]
    core = nx.Graph()
    for i,(u,v) in enumerate(E):
        flip = sum(((s>>i)&1)<<j for j,s in enumerate(seams))
        for t in range(d):
            a,b = u+12*t,v+12*(t^flip)
            adj[a].append((b,i))
            adj[b].append((a,i))
            core.add_edge(a,b)
    assert nx.is_connected(core) and nx.check_planarity(core)[0]
    found = Counter()
    def visit(root,v,first,seen,mask,t):
        for w,i in adj[v]:
            nt = t+L[i]
            if nt>7: continue
            if w==root:
                if nt%2 and first<v:
                    cm = mask|(1<<i)
                    assert nt==7 and cm.bit_count()==seen.bit_count()
                    found[cm] += 1
            elif w>root and not (seen>>w)&1:
                visit(root,w,first,seen|(1<<w),mask|(1<<i),nt)
    for r,row in enumerate(adj):
        for w,i in row:
            if w>r: visit(r,w,w,(1<<r)|(1<<w),1<<i,L[i])
    assert found and set(found.values())=={d}
    return found

def minimal_repairs(h):
    # After adding a cycle, an old minimum either still hits it, or needs
    # one new edge. Retain the candidate iff each edge has a private cycle.
    u = np.uint32
    ms = np.array([0],dtype=u)
    old = []
    for c in sorted(h,key=lambda m:(m.bit_count(),m)):
        hit = (ms & u(c))!=0
        parts = [ms[hit]]
        miss = ms[~hit]
        for b in bits(c):
            z = miss | u(b)
            priv = np.full(z.shape,b,dtype=u)
            for prev in old:
                p = z & prev
                priv |= p * ((p & (p-u(1)))==0)
            parts.append(z[priv==z])
        ms = np.concatenate(parts)
        old.append(u(c))
    assert len(np.unique(ms))==len(ms) and np.all(ms)
    priv = np.zeros_like(ms)
    for c in old:
        p = ms & c
        assert np.all(p)
        priv |= p * ((p & (p-u(1)))==0)
    assert np.all(priv==ms)
    return ms

cache = {}
rows = {2:[],4:[]}
base7 = actual_short(())
assert len(base7)==34
for f,seams in cases:
    d = 2**len(seams)
    found = actual_short(seams)
    h = tuple(sorted(found))
    assert set(h)=={c for c in base7 if all((c&s).bit_count()%2==0 for s in seams)}
    if h not in cache: cache[h]=minimal_repairs(h)
    rows[d].append((f,seams,cache[h],sum(found.values())))
distinct = {}
for d,rs in rows.items():
    distinct[d] = np.unique(np.concatenate([m for f,s,m,n in rs]))
    print("sheets",d,"planar connected face choices",len(rs),
          "minimal case/repairs",sum(len(m) for f,s,m,n in rs),
          "distinct repair vectors",len(distinct[d]),
          "actual unrepaired lift 7-cycle count min/max",min(r[3] for r in rs),max(r[3] for r in rs),
          flush=True)
print("All minimal repairs hit every actual lifted odd cycle shorter than 9;"
      " every repair has a private actual 7-cycle lengthened to exactly 9.",flush=True)

# Regenerate upper-bound certificates from scratch, verified by actual walks
# in the graph on the 35 triples with disjointness as adjacency.
triples = [sum(1<<i for i in t) for t in it.combinations(range(7),3)]
reach = [{a:{a} for a in triples}]
for _ in range(max(L)+2):
    reach.append({a:{v for u in reach[-1][a] for v in triples if not u&v}
                  for a in triples})
solver = Solver(name='g4')
add = solver.add_clause
x = [[1+7*v+c for c in range(7)] for v in range(12)]
flags = list(range(85,115))
nv = 114
def var():
    global nv
    nv += 1
    return nv
for row in x:
    for t in it.combinations(row,4): add([-v for v in t])
    for t in it.combinations(row,5): add(list(t))
for c in range(7): add([x[0][c] if c<3 else -x[0][c]])
for c in range(6):
    eq = var()
    add([eq])
    for row in x:
        a,b = row[c:c+2]
        add([-eq,a,-b])
        ne = var()
        add([-eq,a,b,ne])
        add([-eq,-a,-b,ne])
        eq = ne
for i,(u,v) in enumerate(E):
    ys = []
    for a,b in zip(x[u],x[v]):
        y=var()
        ys.append(y)
        add([-a,-b if L[i]%2 else b,y])
    for extra in (0,1):
        q = L[i]//2+extra
        if q<3:
            for t in it.combinations(ys,q+1):
                add(([] if extra else [-flags[i]])+[-v for v in t])

def color(m,limited=False):
    a = [v for i,v in enumerate(flags) if not (m>>i)&1]
    if limited:
        solver.conf_budget(300)
        if solver.solve_limited(assumptions=a) is not True: return None
    elif not solver.solve(assumptions=a): return None
    model=set(solver.get_model())
    sets=[sum(1<<c for c,v in enumerate(row) if v in model) for row in x]
    assert all(v in triples for v in sets)
    need=0
    for i,(u,v) in enumerate(E):
        if sets[v] not in reach[L[i]][sets[u]]:
            need |= 1<<i
            assert sets[v] in reach[L[i]+2][sets[u]]
    assert need&m==need
    return need,sets

universe=np.array(sorted(map(int,np.union1d(distinct[2],distinct[4])),
                         key=lambda m:(m.bit_count(),m)),dtype=np.uint32)
covered=np.zeros(len(universe),dtype=bool)
pool={}
for j,z in enumerate(universe):
    if covered[j]: continue
    ans=color(int(z))
    assert ans is not None,("uncovered repair",int(z))
    for b in list(bits(ans[0])):
        if ans[0]&b:
            res=color(ans[0]^b,limited=True)
            if res is not None: ans=res
    k,a=ans
    pool[k]=a
    covered |= (universe & np.uint32(k))==k
assert covered.all()
print("Distinct base repair vectors across both degrees",len(universe),
      "all certified by",len(pool),"walk-verified base colorings; sufficient support sizes",
      sorted(Counter(k.bit_count() for k in pool).items()),flush=True)
for d,rs in rows.items():
    f,seams,ms,n=min(rs,key=lambda r:(min(int(m).bit_count() for m in r[2]),r[0]))
    m=min(map(int,ms),key=lambda m:(m.bit_count(),m))
    k=next(k for k in pool if k&m==k)
    print("Example",d,"sheets; faces",[F[i] for i in f],"seam masks",seams,
          "repair indices",ids(m),"lift odd girth 9; terminal triple masks (all sheets)",pool[k])
print("seconds",round(time.monotonic()-start,2))
```
