```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product, islice
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = monotonic()
def elapsed():
    return round(monotonic()-start, 2)

def edge(a, b):
    return (a, b) if a < b else (b, a)

points = set()
for a, b in product((-1, 1), repeat=2):
    p = (0, a, 2*b)
    for _ in range(3):
        points.add(p)
        p = p[1:]+p[:1]
points = sorted(points)
old = sorted((i, j) for i, j in combinations(range(12), 2)
             if sum((a-b)**2 for a, b in zip(points[i], points[j])) in (4, 6))
mid = {e: 12+i for i, e in enumerate(old)}
def lift(p):
    return list(p)+[mid[edge(p[a],p[b])] for a,b in old]
r = lift([points.index(p[1:]+p[:1]) for p in points])
E = {edge(v, mid[e]) for e in old for v in e}
for a,b,c in combinations(range(12),3):
    es = [(a,b),(a,c),(b,c)]
    if all(e in mid for e in es):
        E.update(edge(x,y) for x,y in combinations([mid[e] for e in es],2))
def image(e,p):
    return edge(p[e[0]],p[e[1]])
EO = sorted({tuple(sorted((e,image(e,r),image(image(e,r),r)))) for e in E})
oi = {e:i for i,o in enumerate(EO) for e in o}
adj = [dict() for _ in range(42)]
for (u,v),i in oi.items():
    adj[u][v] = adj[v][u] = 1 << i
assert len(EO)==40 and len(E)==120

cycles = {i:{} for i in range(3,10)}
def walk(s,path,used,mask):
    v = path[-1]
    n = len(path)
    if n>=3 and path[1]<v and s in adj[v]:
        cycles[n].setdefault(mask|adj[v][s],path)
    if n<9:
        for u,b in adj[v].items():
            if u>s and not (used>>u)&1:
                walk(s,path+(u,),used|(1<<u),mask|b)
for s in range(42):
    walk(s,(s,),1<<s,0)

def minimal(masks):
    keep = set()
    for m in sorted(set(masks),key=lambda x:(x.bit_count(),x)):
        s = (m-1)&m
        while s and s not in keep:
            s = (s-1)&m
        if not s:
            keep.add(m)
    return sorted(keep,key=lambda x:(x.bit_count(),x))

forbid = minimal(set().union(*(cycles[i] for i in (3,5,7))))
def valid(m):
    return not any(f&m==f for f in forbid)
seeds = minimal(m for m in cycles[9] if valid(m))
even = minimal(m for k in (4,6,8) for m in cycles[k] if valid(m))
print("minimal forbidden / 9-seed / short-even patterns:",
      len(forbid),len(seeds),len(even), "elapsed",elapsed(),flush=True)

# Reduced ordered binary decision diagram for all admissible masks.
V,L,H = [40,40],[0,1],[0,1]
unique = {}
def node(v,l,h):
    if l==h:
        return l
    key = v,l,h
    p = unique.get(key)
    if p is None:
        p = unique[key] = len(V)
        V.append(v); L.append(l); H.append(h)
    return p

@lru_cache(None)
def meet(a,b):
    if a==0 or b==0: return 0
    if a==1 or a==b: return b
    if b==1: return a
    t = min(V[a],V[b])
    al,ah = (L[a],H[a]) if V[a]==t else (a,a)
    bl,bh = (L[b],H[b]) if V[b]==t else (b,b)
    return node(t,meet(al,bl),meet(ah,bh))

@lru_cache(None)
def minus(a,b):
    if a==0 or b==1 or a==b: return 0
    if b==0: return a
    t = min(V[a],V[b])
    al,ah = (L[a],H[a]) if V[a]==t else (a,a)
    bl,bh = (L[b],H[b]) if V[b]==t else (b,b)
    return node(t,minus(al,bl),minus(ah,bh))

# Bucket by earliest variable to avoid constructing large partial diagrams.
buckets = [[] for _ in range(40)]
for f in forbid:
    p = 0
    for i in reversed(range(40)):
        if f>>i&1:
            p = node(i,1,p)
    buckets[V[p]].append(p)
admiss = 1
for B in reversed(buckets):
    B = list(B)
    while len(B)>1:
        B = [meet(B[i],B[i+1]) if i+1<len(B) else B[i] for i in range(0,len(B),2)]
    if B:
        admiss = meet(admiss,B[0])
    meet.cache_clear()

@lru_cache(None)
def maxima(a,i):
    if a==0 or i==40:
        return a
    if V[a]>i:
        return node(i,0,maxima(a,i+1))
    # With bit i absent, extensions must be maximal and infeasible with i present.
    return node(i,minus(maxima(L[a],i+1),H[a]),maxima(H[a],i+1))

@lru_cache(None)
def count(a):
    if a<2: return a
    return sum(count(b) << (V[b]-V[a]-1) for b in (L[a],H[a]))
root = maxima(admiss,0)
def cardinality(a):
    return count(a)<<V[a]
N = cardinality(root)
print("all admissible masks:",cardinality(admiss),"all maximal masks:",N,
      "BDD allocations:",len(V),"elapsed",elapsed(),flush=True)

def models(a,i=0,m=0):
    if not a:
        return
    if i==40:
        assert a==1
        yield m
        return
    # In an antichain no live path can skip a decision.
    assert V[a]==i
    yield from models(L[a],i+1,m)
    yield from models(H[a],i+1,m|(1<<i))

cap = min(N,2000000)
masks = np.fromiter(islice(models(root),cap),np.uint64,count=cap)
base = nx.Graph(old)
perms = set()
for d in nx.isomorphism.GraphMatcher(base,base).isomorphisms_iter():
    p = lift([d[i] for i in range(12)])
    if not any(all(p[r[v]]==(r[p[v]] if sign==1 else r[r[p[v]]])
                   for v in range(12)) for sign in (1,-1)):
        continue
    perm = tuple(oi[image(o[0],p)] for o in EO)
    assert all(oi[image(e,p)]==perm[i] for i,o in enumerate(EO) for e in o)
    perms.add(perm)
def permute(z,p):
    out = np.zeros_like(z)
    for i,j in enumerate(p):
        out |= ((z>>i)&1)<<j
    return out
canonical = masks.copy()
for p in sorted(perms):
    canonical = np.minimum(canonical,permute(masks,p))
reps,mult = np.unique(canonical,return_counts=True)
sid = np.full(len(reps),-1,dtype=np.int32)
for i,s in enumerate(seeds):
    hit = (reps&s)==s
    sid[hit & (sid<0)] = i
has_even = np.zeros(len(reps),dtype=bool)
for s in even:
    has_even |= (reps&s)==s
keep = (sid>=0) & has_even
print("enumerated",cap,"symmetry actions",len(perms),
      "representatives",len(reps),"maximal with 9-cycle",int(mult[sid>=0].sum()),
      "with 9-cycle AND short even",int(mult[keep].sum()),
      "target representatives",int(keep.sum()),"elapsed",elapsed(),flush=True)

# An explicit map to C9 proves chi_f=9/4 in the target family.
# A map to C7 proves chi_f<=7/3. Do not equate failed homomorphisms
# with failed fractional colorings. Do not constrain maps by rotation.
def hom_solver(q):
    def x(v,c):
        return 1+v*q+c
    def selector(i):
        return 1+42*q+i
    sat = Solver(name="g4")
    for v in range(42):
        row = [x(v,c) for c in range(q)]
        sat.add_clause(row)
        for a,b in combinations(row,2):
            sat.add_clause([-a,-b])
    for i,o in enumerate(EO):
        sel = selector(i)
        for u,v in o:
            for a,b in ((u,v),(v,u)):
                for c in range(q):
                    sat.add_clause([-sel,-x(a,c),x(b,(c+1)%q),x(b,(c-1)%q)])
    def solve(m,cy):
        active = [i for i in range(40) if m>>i&1]
        # Any map of a 9-cycle into C9 is a bijection. In C7 only fix one edge.
        n = 9 if q==9 else 2
        assumptions = [selector(i) for i in active]+[x(v,c) for c,v in enumerate(cy[:n])]
        if not sat.solve(assumptions=assumptions):
            return None
        model = sat.get_model()
        colors = [next(c for c in range(q) if model[x(v,c)-1]>0) for v in range(42)]
        assert all((colors[u]-colors[v])%q in (1,q-1) for i in active for u,v in EO[i])
        return colors
    return solve
to9,to7 = hom_solver(9),hom_solver(7)
target = list(zip(reps[keep].tolist(),mult[keep].tolist(),sid[keep].tolist()))
# The densest masks provide the most informative partial census if time expires.
target.sort(key=lambda t:(-t[0].bit_count(),t[0]))
stats,weighted = Counter(),Counter()
hard,noc9 = [],[]
last = monotonic()
for m,n,i in target:
    if monotonic()-start>258:
        break
    cy = cycles[9][seeds[i]]
    if to9(m,cy) is not None:
        label = "C9"
    else:
        noc9.append(m)
        if to7(m,cy) is not None:
            label = "C7_not_C9"
        else:
            label = "neither"
            hard.append(m)
    stats[label] += 1
    weighted[label] += n
    if monotonic()-last>30:
        print("progress",sum(stats.values()),dict(stats),"elapsed",elapsed(),flush=True)
        last = monotonic()
print("checked representatives:",dict(stats),"weighted mask counts:",dict(weighted),
      "remaining reps:",len(target)-sum(stats.values()),"elapsed",elapsed())
print("first non-C9 masks:",[hex(m) for m in noc9[:20]])
print("non-C7 masks (first 256):",[hex(m) for m in hard[:256]])
```
