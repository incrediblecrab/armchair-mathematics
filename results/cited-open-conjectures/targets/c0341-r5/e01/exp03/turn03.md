```python
from collections import Counter
from itertools import combinations, product
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = monotonic()
def elapsed():
    return round(monotonic() - start, 2)

def edge(a, b):
    return (a, b) if a < b else (b, a)

points = set()
for a, b in product((-1, 1), repeat=2):
    p = (0, a, 2*b)
    for _ in range(3):
        points.add(p)
        p = p[1:] + p[:1]
points = sorted(points)
old = sorted((i, j) for i, j in combinations(range(12), 2)
             if sum((a-b)**2 for a, b in zip(points[i], points[j])) in (4, 6))
mid = {e: 12+i for i, e in enumerate(old)}
def lift(p):
    return list(p) + [mid[edge(p[a], p[b])] for a, b in old]
r = lift([points.index(p[1:]+p[:1]) for p in points])
E = {edge(v, mid[e]) for e in old for v in e}
for a, b, c in combinations(range(12), 3):
    es = [(a,b), (a,c), (b,c)]
    if all(e in mid for e in es):
        E.update(edge(x,y) for x,y in combinations([mid[e] for e in es], 2))
def image(e,p):
    return edge(p[e[0]], p[e[1]])
EO = sorted({tuple(sorted((e, image(e,r), image(image(e,r),r)))) for e in E})
oi = {e:i for i,o in enumerate(EO) for e in o}
adj = [dict() for _ in range(42)]
for (u,v),i in oi.items():
    adj[u][v] = adj[v][u] = 1 << i

cycles = {i:{} for i in range(3,10)}
def walk(s,path,used,mask):
    v,n = path[-1],len(path)
    if n>=3 and path[1]<v and s in adj[v]:
        cycles[n].setdefault(mask|adj[v][s], path)
    if n<9:
        for u,b in adj[v].items():
            if u>s and not (used>>u)&1:
                walk(s,path+(u,),used|(1<<u),mask|b)
for s in range(42):
    walk(s,(s,),1<<s,0)

def minimal(masks):
    keep = set()
    for m in sorted(set(masks), key=lambda x:(x.bit_count(),x)):
        t = (m-1)&m
        while t and t not in keep:
            t = (t-1)&m
        if not t:
            keep.add(m)
    return sorted(keep, key=lambda x:(x.bit_count(),x))

forbid = minimal(set().union(*(cycles[i] for i in (3,5,7))))
def valid(m):
    return not any(f&m==f for f in forbid)
seeds = minimal(m for m in cycles[9] if valid(m))
even = minimal(m for k in (4,6,8) for m in cycles[k] if valid(m))
assert (len(forbid),len(seeds),len(even)) == (514,2824,1254)

# Enumerate minimal deletions directly. Each selected deletion must retain
# a private forbidden pattern; losing its last private pattern is irreversible.
full = (1<<40)-1
inc = {1<<i:sum(1<<j for j,f in enumerate(forbid) if f>>i&1)
       for i in range(40)}
exc = {b:~x for b,x in inc.items()}
masks = []
def search(available, unhit, private, retained):
    if not unhit:
        masks.append(retained)
        return
    f = forbid[(unhit & -unhit).bit_length()-1]
    choices = f & available
    while choices:
        b = choices & -choices
        choices ^= b
        available ^= b
        ex = exc[b]
        new = [c & ex for c in private]
        if 0 not in new:
            new.append(unhit & inc[b])
            search(available, unhit & ex, new, retained ^ b)
search(full, (1<<len(forbid))-1, [], full)
assert len(masks)==len(set(masks))==627134
print("independent transversal census:",len(masks),"elapsed",elapsed(),flush=True)

base = nx.Graph(old)
perms = set()
for d in nx.isomorphism.GraphMatcher(base,base).isomorphisms_iter():
    p = lift([d[i] for i in range(12)])
    if any(all(p[r[v]] == (r[p[v]] if sign==1 else r[r[p[v]]])
               for v in range(12)) for sign in (1,-1)):
        perms.add(tuple(oi[image(o[0],p)] for o in EO))
z = np.asarray(masks,dtype=np.uint64)
canonical = z.copy()
for p in perms:
    q = np.zeros_like(z)
    for i,j in enumerate(p):
        q |= ((z>>i)&1)<<j
    canonical = np.minimum(canonical,q)
reps,mult = np.unique(canonical,return_counts=True)
sid = np.full(len(reps),-1,dtype=np.int32)
for i,s in enumerate(seeds):
    hit = (reps&s)==s
    sid[(sid<0)&hit] = i
has_even = np.zeros(len(reps),dtype=bool)
for s in even:
    has_even |= (reps&s)==s
keep = (sid>=0)&has_even
ms,ns,ids = reps[keep],mult[keep],sid[keep]
assert len(ms)==154939 and int(ns.sum())==618421
print("target:",len(ms),"representatives,",int(ns.sum()),"masks; elapsed",elapsed(),flush=True)

# A direct (7:3)-coloring, not a homomorphism to the 7-cycle.
# Require EXACTLY three colors at each vertex. Edge selectors are optional;
# only retained orbits are assumed active. No rotation condition on colors.
sat = Solver(name="m22")
def x(v,c):
    return 7*v+c+1
def selector(i):
    return 42*7+i+1
for v in range(42):
    row = [x(v,c) for c in range(7)]
    for t in combinations(row,5):
        sat.add_clause(list(t))
    for t in combinations(row,4):
        sat.add_clause([-a for a in t])
for i,o in enumerate(EO):
    for u,v in o:
        for c in range(7):
            sat.add_clause([-selector(i),-x(u,c),-x(v,c)])

def verify_palette(colors):
    assert len(colors)==42 and all(t.bit_count()==3 and 0<=t<128 for t in colors)
    return sum(1<<i for i,o in enumerate(EO)
               if all(not (colors[u]&colors[v]) for u,v in o))

def solve(m,cy):
    act = [selector(i) for i in range(40) if m>>i&1]
    a,b,c,d = cy[:4]
    # Normalize consecutive triples. The third shares >=2 colors with the
    # first; the fourth shares >=2 with the second. The first two are disjoint,
    # so their two internal color permutations can be chosen independently.
    fixed = [x(a,i) for i in (0,1,2)]+[x(b,i) for i in (3,4,5)]
    fixed += [x(c,i) for i in (0,1)]+[x(d,i) for i in (3,4)]
    if not sat.solve(assumptions=act+fixed):
        return None
    model = sat.get_model()
    colors = [sum(1<<i for i in range(7) if model[x(v,i)-1]>0)
              for v in range(42)]
    cover = verify_palette(colors)
    assert m&cover==m
    return cover,colors

# Group neighboring masks so one verified palette can certify several without
# additional solves. Include the old LP maximum as an independently checked
# example of whether failure to map to C7 actually obstructs a (7:3)-coloring.
m0 = 0x555617196d
cy0 = (0,12,1,19,20,18,3,24,14)
result0 = solve(m0,cy0)
print("66/29 example, (7:3) palette in vertex order:",
      None if result0 is None else result0[1],flush=True)

N = len(ms)
good = np.zeros(N,dtype=bool)
failed = np.zeros(N,dtype=bool)
calls = 0
last = monotonic()
for lo in range(0,N,512):
    hi = min(N,lo+512)
    group = ms[lo:hi]
    for j in range(lo,hi):
        if good[j]:
            continue
        if monotonic()-start>269:
            break
        m = int(ms[j])
        res = solve(m,cycles[9][seeds[int(ids[j])]])
        calls += 1
        if res is None:
            failed[j] = True
        else:
            cover,colors = res
            hits = (group & cover)==group
            assert hits[j-lo] and not np.any(failed[lo:hi]&hits)
            good[lo:hi] |= hits
    if monotonic()-last>25:
        print("progress: good",int(good.sum()),"failed",int(failed.sum()),
              "calls",calls,"elapsed",elapsed(),flush=True)
        last = monotonic()
    if monotonic()-start>269:
        break
print("direct (7:3) certificates, representatives / masks:",int(good.sum()),int(ns[good].sum()))
print("no (7:3) via direct SAT, representatives / masks:",int(failed.sum()),int(ns[failed].sum()))
print("untested representatives / masks:",int((~(good|failed)).sum()),int(ns[~(good|failed)].sum()))
print("first untested:",next((hex(int(ms[i])) for i in range(N) if not (good[i] or failed[i])),None))
print("first failed masks:",[hex(int(m)) for m in ms[failed][:100]])
print("SAT calls",calls,"elapsed",elapsed())
```
