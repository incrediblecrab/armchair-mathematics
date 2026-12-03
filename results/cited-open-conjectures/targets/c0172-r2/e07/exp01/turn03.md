```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver

L, R, tri = (0,1,2,6,5), (0,5,6,3,4), (2,3,6)
k = (0,0,0,2,3)
faces = []
s = 0
for i, n in enumerate(k):
    for _ in range(n):
        faces.append((i,5+s,5+(s+1)%5))
        s = (s+1)%5
    faces.append((i,(i+1)%5,5+s))
assert len(faces) == 10 and s == 0

def canon(w):
    names = {}
    return tuple(names.setdefault(v,len(names)) for v in w)

W = [w for w in product(range(4),repeat=5) if w == canon(w)]
P = [w for w in W if len(set(w)) == 3 and all(w[i-1] != w[i] for i in range(5))]
profiles = [(w,0) for w in W] + [(w,t) for w in P for t in (1,2)]
def cm(cs):
    m = 0
    for v in cs:
        m |= 1 << v
    return m

# Exact child boundary masks. All five cap guards force every hub triangle
# rainbow. Conversely, assigning their missing colors satisfies every cap
# vertex and does not change any sleeve outer mask. Sleeve guards range
# over all four colors, independently (not just their missing colors).
rings = [a for a in product(range(4),repeat=5)
         if len(set(a)) == 3 and all(a[i-1] != a[i] for i in range(5))]
assert len(rings) == 120
inn = [set() for _ in range(5)]
for f in faces:
    for v in f:
        if v >= 5:
            inn[v-5].update(u for u in f if u < 5)

@lru_cache(None)
def child(side,w):
    cyc,mark = ((L,0),(R,448))[side]
    port = tuple(cyc[-j%5] for j in range(5))
    b = tuple(w[-j%5] for j in range(5))
    guarded = [f for i,f in enumerate(faces) if mark >> i & 1]
    additions = {0}
    for f in guarded:
        mult = sum(1 << (4*port[u-5]) for u in f if u >= 5)
        additions = {a | (mult << color) for a in additions for color in range(4)}
    states = set()
    for a in rings:
        c = a+b
        if any(len({c[u] for u in f}) != 3 for f in guarded):
            continue
        masks = [cm([b[j-1],b[(j+1)%5]]+[a[u] for u in inn[j]]) for j in range(5)]
        packed = sum(m << (4*v) for m,v in zip(masks,port))
        states.update(packed | extra for extra in additions)
    return np.array(sorted(states), dtype=np.uint32)

N = [set() for _ in range(7)]
for cyc in ((0,1,2,3,4),L,R,tri):
    for i,v in enumerate(cyc):
        u = cyc[i-1]
        N[v].add(u)
        N[u].add(v)
retire = np.array([(m&15).bit_count() >= 3 and (m>>4).bit_count() >= 3
                   for m in range(256)])
good = np.array([m.bit_count() >= 3 for m in range(16)])
achieved = [0,0]
statecount = [0,0]
for w in W:
    outs = [[],[]]
    for xy in product(range(4),repeat=2):
        c = w+xy
        a = child(0,tuple(c[u] for u in L))
        b = child(1,tuple(c[u] for u in R))
        if not len(a) or not len(b):
            continue
        base = sum(cm(c[u] for u in ns) << (4*v) for v,ns in enumerate(N))
        joined = np.bitwise_or.outer(a,b).ravel() | np.uint32(base)
        rainbow = len({c[u] for u in tri}) == 3
        for g in (0,1):
            if g and not rainbow:
                continue
            for extra in ([0] if not g else
                          [sum(1 << (4*v+z) for v in tri) for z in range(4)]):
                exact = joined | np.uint32(extra)
                root = exact[retire[exact >> 20]] & np.uint32((1<<20)-1)
                if root.size:
                    outs[g].append(np.unique(root))
    for g,parts in enumerate(outs):
        if not parts:
            continue
        q = np.unique(np.concatenate(parts))
        statecount[g] += len(q)
        masks = (q[:,None] >> np.arange(0,20,4,dtype=np.uint32)) & 15
        ok = good[masks]
        if np.any(np.all(ok,axis=1)):
            achieved[g] |= 1 << profiles.index((w,0))
        if w in P:
            achieved[g] |= 1 << profiles.index((w,2))
            if np.any(np.all(ok | ((masks & (15 ^ cm(w))) != 0),axis=1)):
                achieved[g] |= 1 << profiles.index((w,1))

for g,h in enumerate(achieved):
    print("central guard",g,"exact (canonical root word, labeled masks) states",statecount[g],
          "exact profile image",f"{h:016x}","finished words",(h & ((1<<51)-1)).bit_count())
assert achieved[1] & int("1578000000000000",16) == int("1578000000000000",16)

# Independent unrestricted CNF and explicit witness for the guarded near miss.
adj = [set() for _ in range(7)]
def new():
    adj.append(set())
    return len(adj)-1
def triangle(a,b,c):
    for u,v in ((a,b),(b,c),(c,a)):
        adj[u].add(v)
        adj[v].add(u)
def guard(f):
    v = new()
    for i,u in enumerate(f):
        triangle(v,u,f[i-1])
for cyc,M in ((L,0),(R,448)):
    A = tuple(new() for _ in range(5))
    h = new()
    B = tuple(cyc[-i%5] for i in range(5))
    for i in range(5):
        f = (h,A[i],A[(i+1)%5])
        triangle(*f)
        guard(f)
    for i,f in enumerate(faces):
        f = tuple((A+B)[v] for v in f)
        triangle(*f)
        if M >> i & 1:
            guard(f)
triangle(*tri)
guard(tri)
def lit(v,c):
    return 4*v+c+1
clauses = []
for v,ns in enumerate(adj):
    clauses.append([lit(v,c) for c in range(4)])
    clauses.extend([-lit(v,a),-lit(v,b)] for a,b in combinations(range(4),2))
    t = min(len(ns),3)
    for S in combinations(range(4),t-1):
        clauses.append([lit(u,c) for u in sorted(ns) for c in range(4) if c not in S])
with Solver(name="g3",bootstrap_with=clauses) as solver:
    assert solver.solve()
    model = set(solver.get_model())
color = tuple(next(c for c in range(4) if lit(v,c) in model) for v in range(len(adj)))
counts = tuple(len({color[u] for u in ns}) for ns in adj)
assert all(n >= min(3,len(ns)) for n,ns in zip(counts,adj))
print("unrestricted SAT witness; vertex order: junction 0..6, then for each child",
      "a0..a4,hub,cap guards 0..4,marked sleeve guards in face order; central guard last")
print("V",len(adj),"E",sum(map(len,adj))//2,"colors",color,"open-neighbor counts",counts)
```
