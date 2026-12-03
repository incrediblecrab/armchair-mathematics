```python
from itertools import combinations
from time import monotonic
from collections import Counter
from pysat.solvers import Solver

start = monotonic()
deadline = start + 265
n, b, t = 27, 11, 4
V = range(n)
def edge(u, v):
    return (u, v) if u < v else (v, u)

rim = {edge(u, (u+1) % n) for u in V}
ch = [(u,v) for u,v in combinations(V,2) if min(v-u,n-v+u) not in (1,2,4)]
idx = {e:i for i,e in enumerate(ch,1)}
m = len(ch)
oldpages = [[idx[edge(x % n,(x+5*i+1) % n)]
             for i in range(1,t+1) for x in [p-i]] for p in (0,1)]
old = sorted(oldpages[0]+oldpages[1])
def cross(e,f):
    a,b = e
    c,d = f
    return a<c<b<d or c<a<d<b

def cycle_sets(k):
    for ts in combinations(range(n-k+1),k):
        vs = tuple(x+i for i,x in enumerate(ts))
        if vs[0] or vs[-1] != n-1:
            yield vs

sets = list(cycle_sets(b))
sid = {s:i for i,s in enumerate(sets)}
cuts = [[idx[e] for e in combinations(s,2) if e in idx] for s in sets]
hit = [0]*(m+1)
for i,cl in enumerate(cuts):
    bit = 1 << i
    for j in cl:
        hit[j] |= bit
allsets = (1 << len(sets))-1
def survivors(ids):
    z = allsets
    for j in ids:
        z &= ~hit[j]
    return z

base_edges = rim | {ch[j-1] for j in old}
def odd_girth(edges):
    adj = [set() for _ in V]
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    best = n+2
    for u in V:
        layer = {u}
        for d in range(1,best):
            layer = {v for w in layer for v in adj[w]}
            if d%2 and u in layer:
                best = d
                break
    return best
nb = survivors(old).bit_count()
nb1 = sum(not any(e in base_edges for e in combinations(s,2)) for s in cycle_sets(b+1))
assert nb and nb1 == 0 and odd_girth(base_edges) == 7
assert all(not cross(ch[j-1],ch[h-1]) for P in oldpages for j,h in combinations(P,2))
print("baseline n=27: alpha=11, odd girth=7, #11-sets =",nb,
      "; cycle #11-sets =",len(sets),flush=True)

# Dihedral images are valid both for independent-set cuts and for
# infeasible mandatory-edge cores, even if the image moves an old chord.
maps = [tuple((a+sgn*v)%n for v in V) for sgn in (1,-1) for a in V]
emap = [[0]+[idx[edge(g[u],g[v])] for u,v in ch] for g in maps]
orb = {}
for i,s in enumerate(sets):
    if i not in orb:
        o = tuple(sorted({sid[tuple(sorted(g[v] for v in s))] for g in maps}))
        for h in o:
            orb[h] = o

try:
    sol = Solver(name='cadical195')
except Exception as exc:
    from pysat.solvers import NoSuchSolverError
    if not isinstance(exc, NoSuchSolverError):
        raise
    sol = Solver(name='g4')
add = sol.add_clause
for j in range(1,m+1):
    p,q = m+j,2*m+j
    for cl in ((-p,j),(-q,j),(-j,p,q),(-p,-q)):
        add(cl)
for j,e in enumerate(ch,1):
    for h in range(1,j):
        if cross(e,ch[h-1]):
            add([-m-j,-m-h])
            add([-2*m-j,-2*m-h])
for i,j in enumerate(old):
    add([-2*m-j]+old[:i])  # First retained old edge can be on page zero.

# Positive antecedent literals: 0 means true, None means false.
E = [[None]*n for _ in V]
D = [[None]*n for _ in V]
top = 3*m
for u,v in combinations(V,2):
    dist = min(v-u,n-v+u)
    E[u][v] = E[v][u] = 0 if dist==1 else idx.get((u,v))
    if dist == 2:
        D[u][v] = D[v][u] = 0
    elif dist not in (1,3):
        top += 1
        D[u][v] = D[v][u] = top

def forbid(*xs):
    if None not in xs:
        add([-x for x in xs if x])

# D contains every pair joined by a two-step walk. Such pairs cannot be
# adjacent; two vertices both two steps from a center cannot be adjacent.
for u,v in combinations(V,2):
    forbid(E[u][v],D[u][v])
    for w in V:
        if w in (u,v):
            continue
        x,y,z = E[u][w],E[v][w],D[u][v]
        if x is not None and y is not None and z != 0:
            add(([-x] if x else [])+([-y] if y else [])+([z] if z else []))
        forbid(E[u][v],D[u][w],D[v][w])

# Propagation shortcut for every two-chord triangle/pentagon obstruction.
pairs = 0
for j,(a,c) in enumerate(ch,1):
    adj = [{(u-1)%n,(u+1)%n} for u in V]
    adj[a].add(c)
    adj[c].add(a)
    for u in V:
        layer = {u}
        for _ in range(4):
            layer = {v for w in layer for v in adj[w]}
        for v in layer:
            h = idx.get((u,v),0)
            if h>j:
                add([-j,-h])
                pairs += 1

loaded = set()
def load(i):
    if i not in loaded:
        for h in orb[i]:
            add(cuts[h])
        loaded.update(orb[i])
for c in V:
    s = tuple(j for j in V if (c-b*j)%n < b)
    assert len(s)==b and all(j not in cuts[sid[s]] for j in old)
    load(sid[s])
print("chords, two-chord conflicts, initial cuts:",m,pairs,len(loaded),flush=True)

cores = set()
stats = Counter()
candidate = None
def check(S,until):
    global candidate
    if any(K.issubset(S) for K in cores):
        return "excluded"
    while monotonic()<until:
        sol.conf_budget(1800)
        res = sol.solve_limited(assumptions=sorted(S))
        if res is None:
            continue
        if not res:
            K = sol.get_core() or []
            assert set(K)<=S
            for g in emap:
                T = frozenset(g[x] for x in K)
                if T not in cores:
                    cores.add(T)
                    add([-x for x in T])
            return "excluded"
        model = {v for v in sol.get_model() if v>0}
        ids = [j for j in range(1,m+1) if j in model]
        z = survivors(ids)
        stats["models"] += 1
        if not z:
            pages = [[ch[j-1] for j in ids if p*m+j in model] for p in (1,2)]
            edges = rim | set(pages[0]) | set(pages[1])
            assert all(not cross(e,f) for P in pages for e,f in combinations(P,2))
            assert odd_girth(edges)>=7 and len(set(ids)&set(old))>=4
            alpha = next(k for k in range(b-1,0,-1)
                         if any(all(e not in edges for e in combinations(s,2)) for s in cycle_sets(k)))
            candidate = (pages,odd_girth(edges),alpha)
            return "candidate"
        while z:
            i = (z & -z).bit_length()-1
            assert i not in loaded
            load(i)
            for h in orb[i]:
                z &= ~(1<<h)
    return "pending"

# Start close to the given object, but do not fix pages or forbid any
# additional old edges. A completed four-subset sweep covers the full class.
pending = []
for r in range(8,3,-1):
    jobs = [frozenset(s) for s in combinations(old,r)]
    for S in jobs:
        if monotonic()>=deadline or candidate:
            break
        if check(S,min(deadline,monotonic()+3.0))=="pending":
            pending.append(S)
    solved = sum(any(K<=S for K in cores) for S in jobs)
    print("retained",r,"excluded",solved,"of",len(jobs),
          "models",stats["models"],"cuts",len(loaded),
          "seconds",round(monotonic()-start,1),flush=True)
    if candidate or monotonic()>=deadline:
        break
jobs4 = [frozenset(s) for s in combinations(old,4)]
while not candidate and monotonic()<deadline:
    remaining = [S for S in jobs4 if not any(K<=S for K in cores)]
    if not remaining:
        break
    for S in remaining:
        if candidate or monotonic()>=deadline:
            break
        check(S,min(deadline,monotonic()+7.0))
print("FINAL coverage by retention:",
      [(r,sum(any(K<=frozenset(s) for K in cores) for s in combinations(old,r)))
       for r in range(4,9)],"candidate",candidate,flush=True)
print("remaining 4-subsets (indices into old edge list):",
      [tuple(i for i,j in enumerate(old) if j in S) for S in jobs4 if not any(K<=S for K in cores)])
print("old edge list:",[ch[j-1] for j in old])
sol.delete()
```
