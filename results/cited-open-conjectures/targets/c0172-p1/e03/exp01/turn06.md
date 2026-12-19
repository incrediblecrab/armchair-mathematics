```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import numpy as np
from pysat.solvers import Glucose3

# Independently count unrestricted maps on actual filled graphs for the
# margin-one frame from turn 1. Guard colors are summed, not fixed.
K = range(4)
n = 16
F = sorted([(0,1,2),(13,14,15)] +
           [(i,i+d,i+3) for i in range(13) for d in (1,2)])
cut = {(7,9,10),(6,7,9),(4,6,7),(3,4,6),(1,3,4),(7,8,10),
       (9,10,12),(10,12,13),(10,11,13)}
outer = (1,3,6,9,12,13,11,10,8,7,4)
holes = ((0,2,1,3),(13,12,15,14))
marked = ((0,2,3),(12,14,15))
removed = {f for f in F for h in holes if {h[0],h[2]} <= set(f)}
assert len(removed)==4 and not cut & removed
faces = [f for f in F if f not in cut|removed]

def edges(f):
    return [tuple(sorted((v,f[i-1]))) for i,v in enumerate(f)]

def adjacency(k,walks):
    E = Counter(e for f in walks for e in edges(f))
    assert all(len(set(f))==len(f) for f in walks)
    assert all(t==2 for t in E.values()) and k-len(E)+len(walks)==2
    N = [set() for _ in range(k)]
    for a,b in E:
        assert a!=b
        N[a].add(b)
        N[b].add(a)
    return N

N = adjacency(n,[outer,*holes,*faces])
rim = set().union(*holes)
U = sorted(set(range(n))-rim)
assert U==list(range(4,12))
def cmask(cs):
    return sum(1<<c for c in set(cs))

def tensor(s,fn):
    s = tuple(sorted(s))
    return s,np.array([fn(dict(zip(s,cs))) for cs in product(K,repeat=len(s))],
                      dtype=object).reshape((4,)*len(s))

stars = [tensor(N[v],lambda d: int(len(set(d.values()))>=min(3,len(d)))) for v in U]

def count(factors):
    # Every factor is contained in an interval of at most seven frame vertices.
    dp = np.array(1,dtype=object)
    for v in range(n):
        low = max(0,v-6)
        dp = np.repeat(dp[...,None],4,axis=-1)
        for s,A in factors:
            if max(s)!=v:
                continue
            assert min(s)>=low
            dp *= A.reshape(tuple(4 if u in s else 1 for u in range(low,v+1)))
        if v>=6:
            dp = dp.sum(axis=0)
    return int(dp.sum())

def rimtype(h,f,d):
    a,b,c,e = (d[v] for v in h)
    if a==b or b==c or c==e or e==a or len({d[v] for v in f})<3:
        return -1
    return 2*(a!=c)+(b!=e)

indicators = [[tensor(h,lambda d,j=j,h=h,f=f: int(rimtype(h,f,d)==j))
               for j in K] for h,f in zip(holes,marked)]
framecounts = {a+b:count(stars+[indicators[0][i],indicators[1][j]])
               for i,a in enumerate("ABCD") for j,b in enumerate("ABCD")}
print("exact labeled frame counts",{p:z for p,z in framecounts.items() if z},flush=True)

pop = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
satmask = np.array([15 if i.bit_count()>=3 else i for i in range(16)],dtype=np.uint8)
specs = tuple(product(range(2),(2,3)))  # (quarter-turn, path length)

def capfactor(h,f,rot,m):
    r = list(range(4))
    a,x,b,y = r[rot:]+r[:rot]
    k = 4+m-1
    path = [x,*range(4,k),y]
    tris = [tuple(h.index(v) for v in f)]
    for u,v in zip(path,path[1:]):
        tris.extend(((a,u,v),(b,u,v)))
    old = [set() for _ in range(k)]
    for i,v in enumerate(h):
        old[i].update(h.index(w) for w in N[v] if w in h)
    rows = np.arange(4**len(tris),dtype=np.uint32)
    guards = np.zeros((len(rows),k),dtype=np.uint8)
    for i,t in enumerate(tris):
        for v in t:
            old[v].update(w for w in t if w!=v)
        cols = list(t)
        gbit = (1<<((rows>>(2*i))&3)).astype(np.uint8)
        guards[:,cols] = guards[:,cols] | gbit[:,None]

    @lru_cache(None)
    def local(word):
        hist = Counter()
        for internal in product(K,repeat=m-1):
            phi = word+internal
            if any(len({phi[v] for v in t})!=3 for t in tris):
                continue
            base = np.array([cmask(phi[w] for w in ws) for ws in old],dtype=np.uint8)
            M = guards | base
            good = M[(pop[M[:,4:]]>=3).all(axis=1),:4]
            digits = satmask[good].astype(np.int32)
            codes = sum(digits[:,i]<<(4*i) for i in K)
            vals,cts = np.unique(codes,return_counts=True)
            hist.update({int(z):int(t) for z,t in zip(vals,cts)})
        return [(tuple((z>>(4*i))&15 for i in K),t) for z,t in hist.items()]

    @lru_cache(None)
    def weight(word,ext):
        return sum(t for inside,t in local(word)
                   if all((a|b).bit_count()>=3 for a,b in zip(inside,ext)))

    scope = set(h).union(*(N[v] for v in h))
    outside = [N[v]-set(h) for v in h]
    def entry(d):
        w = tuple(d[v] for v in h)
        if any(c==w[i-1] for i,c in enumerate(w)):
            return 0
        order = list(dict.fromkeys(w+tuple(K)))
        p = {c:i for i,c in enumerate(order)}
        return weight(tuple(p[c] for c in w),
                      tuple(cmask(p[d[v]] for v in ns) for ns in outside))
    return tensor(scope,entry)

caps = [{s:capfactor(h,f,*s) for s in specs} for h,f in zip(holes,marked)]
counts = [[count(stars+[caps[0][s],caps[1][t]]) for t in specs] for s in specs]
assert all(z>0 and z%24==0 for row in counts for z in row)
print("unrestricted labeled final-graph counts; both axes (rotation,m) =",specs)
for s,row in zip(specs,counts):
    print(s,row)

# Second construction for the even/even witness: only one-hot and
# open-neighborhood threshold clauses. No forced rainbow or boundary pins.
walks = [outer]
k = n
def add(f,guard):
    global k
    if guard:
        g = k
        k += 1
        walks.extend((f[i-1],v,g) for i,v in enumerate(f))
    else:
        walks.append(f)
for f in faces:
    add(f,f in marked)
for a,x,b,y in holes:
    w = k
    k += 1
    for u,v in [(x,w),(w,y)]:
        add((a,u,v),True)
        add((b,u,v),True)
A = adjacency(k,walks)
def X(v,c):
    return 1+4*v+c
clauses = []
for v,ns in enumerate(A):
    clauses.append([X(v,c) for c in K])
    clauses.extend([-X(v,c),-X(v,d)] for c,d in combinations(K,2))
    t = min(len(ns),3)
    if t:
        for S in combinations(K,t-1):
            clauses.append([X(u,c) for u in ns for c in K if c not in S])
with Glucose3(bootstrap_with=clauses) as sol:
    assert sol.solve()
    model = sol.get_model()
phi = [next(c for c in K if model[X(v,c)-1]>0) for v in range(k)]
seen = [len({phi[u] for u in ns}) for ns in A]
assert all(z>=min(3,len(ns)) for z,ns in zip(seen,A))
print("even/even: V,E,bounded faces",k,sum(map(len,A))//2,len(walks)-1,
      "color word","".join(map(str,phi)),"colors seen",dict(Counter(seen)),
      "new vertices in order: guards of sorted marked faces, then per hole",
      "midpoint and guards of (a,x,w),(b,x,w),(a,w,y),(b,w,y)")
```
