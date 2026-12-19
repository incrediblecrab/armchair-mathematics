```python
import itertools as it
import numpy as np
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

n = 5
P = [(x,y) for x in range(n+1) for y in range(n+1-x)]
I = [p for p in P if min(*p,n-sum(p)) > 0]
dirs = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
adj = {p:{plus(p,d) for d in dirs}.intersection(P) for p in P}
edges, rows = [], []
for p in P:
    for q in sorted(adj[p]):
        opp = adj[p] & adj[q]
        if p < q and len(opp)==2:
            edges.append((p,q))
            rows.append([int(a==p or a==q)-int(a in opp) for a in P])
H = np.array(rows,dtype=np.int64)
D = H[:,[P.index(p) for p in I]]
m,k = D.shape

# All one-dimensional intersections of the fixed-boundary rhombus hyperplanes.
# Compute cofactor null vectors with an exact integer minor recurrence.
normals = sorted({tuple(row if row[np.flatnonzero(row)[0]]>0 else -row)
                  for row in D if row.any()})
A = np.array(normals,dtype=np.int64)
rays = set()
bases = it.combinations(range(len(A)),k-1)
while chunk := list(it.islice(bases,1000)):
    ar = A[np.array(chunk)]
    mins = {(): 1}
    for size in range(1,k):
        mins = {c:sum((-1)**(size-1+j)*ar[:,size-1,c[j]]*mins[c[:j]+c[j+1:]]
                      for j in range(size)) for c in it.combinations(range(k),size)}
    w = np.stack([(-1)**j*mins[tuple(t for t in range(k) if t!=j)] for j in range(k)],axis=1)
    g = np.gcd.reduce(abs(w),axis=1)
    for v in np.unique(w[g>0]//g[g>0,None],axis=0):
        rays.update((tuple(v),tuple(-v)))
R = np.array(sorted(rays))
S = R @ D.T
cap = max(2,int(abs(S).max()))
print("rank, interior, rhombi, hyperplanes, oriented rays, slack cap:",
      n,k,m,len(A),len(R),cap,flush=True)

pool = IDPool()
sol = Solver(name='g4')
def clause(*c): sol.add_clause([int(a) for a in c])
T = [[0]+[pool.id() for _ in range(cap)] for i in range(m)]
for row in T:
    for a,b in zip(row[1:],row[2:]): clause(-b,a)

# Every hive slack vector balances the six edges around each interior point.
# Encode necessary comparisons on the clipped slacks without bounding a hive.
for p in I:
    e = [edges.index(tuple(sorted((p,plus(p,d))))) for d in dirs]
    assert np.array_equal(H[e[0]]-H[e[3]],H[e[4]]-H[e[1]])
    assert np.array_equal(H[e[0]]-H[e[3]],H[e[2]]-H[e[5]])
    t = {s:pool.id() for s in range(1-cap,cap+1)}
    for s in range(2-cap,cap+1): clause(-t[s],t[s-1])
    for a,b in [(e[0],e[3]),(e[4],e[1]),(e[2],e[5])]:
        for u in range(cap+1):
            for j in range(cap):
                clause(*([-T[a][u]] if u else []),T[b][j+1],t[u-j])
                clause(*([-T[b][u]] if u else []),T[a][j+1],-t[j-u+1])

V = set(rays)|set(it.product((-1,0,1),repeat=k))
V.discard((0,)*k)
guards, defective = [], []
for v in sorted(V):
    s = D @ v
    if -s.min()>cap: continue
    need = [T[i][-s[i]] for i in np.flatnonzero(s<0)]
    g = pool.id()
    guards.append(g)
    clause(g,*[-a for a in need])  # feasible move implies g
    if v in rays and s.min() < -1:
        z = pool.id()
        for i in np.flatnonzero(s<0): clause(-z,T[i][1])
        clause(-z,-g)
        defective.append(z)
clause(*defective)
for c in CardEnc.atmost(guards,2,vpool=pool).clauses: clause(*c)

# A passing cone has at least three distinct oriented arrangement rays.
# With <=2 unit moves at least one tangent ray must therefore be infeasible.
# The z clause above is necessary even when the cone has lineality.
def bitmask(col):
    return int.from_bytes(np.packbits(col,bitorder="little").tobytes(),"little")
allr = (1<<len(R))-1
ok = [bitmask(s>=0) for s in S.T]
eq = [bitmask(s==0) for s in S.T]
@lru_cache(maxsize=50000)
def passes(Z):
    b = e = allr
    for i in Z:
        b &= ok[i]
        e &= eq[i]
    if b.bit_count()<3: return False
    def ix(bits): return (bits & -bits).bit_length()-1
    v = R[ix(b)]
    rest = b
    while rest:
        j = ix(rest); rest &= rest-1
        w = R[j]
        pairs = [(a,c) for a,c in it.combinations(range(k),2)
                 if v[a]*w[c]!=v[c]*w[a]]
        if pairs: break
    else: return False
    if b==e: return True
    a,c = pairs[0]
    det = v[a]*w[c]-v[c]*w[a]
    inplane = bitmask(np.all(det*R ==
        (R[:,a]*w[c]-R[:,c]*w[a])[:,None]*v +
        (v[a]*R[:,c]-v[c]*R[:,a])[:,None]*w,axis=1))
    return bool(b & ~inplane)

stats = Counter()
for step in range(12000):
    if not sol.solve():
        print("EXACT UNSAT, rank",n,"cuts",dict(stats),flush=True)
        break
    model = set(sol.get_model())
    r = np.array([sum(a in model for a in row[1:]) for row in T])
    Z = tuple(np.flatnonzero(r==0))
    if not passes(Z):
        core = list(Z)
        for i in Z:
            test = tuple(j for j in core if j!=i)
            if not passes(test): core = list(test)
        clause(*(T[i][1] for i in core))
        stats["support"]+=1
        continue
    print("PASSING relaxation; clipped slacks (cap means >=cap)",r.tolist(),
          "cuts",dict(stats),flush=True)
    break
else: print("iteration limit, not exhaustion",dict(stats))
```
