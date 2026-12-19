```python
from itertools import product, combinations
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
import numpy as np

def edge(u,v):
    return tuple(sorted((u,v)))
def edges(fs):
    return {edge(u,v) for f in fs for u,v in combinations(f,2)}
def adj(E,n):
    N = [set() for _ in range(n)]
    for u,v in E:
        assert u != v
        N[u].add(v)
        N[v].add(u)
    return N
def good(N,c,v):
    return len({c[w] for w in N[v]}) >= min(3,len(N[v]))

rim = tuple(range(6))
Q,A,B,S,X = (0,2,4),(1,3,5),(6,7,8),(9,10,11),(12,13,14)
F = []
for i in range(3):
    j = (i+1)%3
    F.extend([(A[i-1],Q[i],B[i]), (Q[i],A[i],S[i]), (A[i],B[i],S[i]),
              (B[i],Q[i],S[i]), (B[i],A[i],X[i]), (X[i],A[i],B[j])])
E = edges(F)
N = adj(E,15)
# Close the outer hexagon without introducing any seam chord or changing
# the open neighborhood of any guard. The last triangle is the outer face.
extra = [(B[i],X[i],B[(i+1)%3]) for i in range(3)] + [B]
EF = edges(F+extra)
NF = adj(EF,15)
cycle = {edge(i,(i+1)%6) for i in rim}
assert EF-E == edges([B]) and edges([B]).isdisjoint(E)
assert all(N[v]==NF[v] for v in S+X+rim)
inc = Counter(e for f in F+extra for e in edges([f]))
assert {e for e in inc if inc[e]==1} == cycle and max(inc.values())==2
print("Exterior completion adds edges:", sorted(EF-E),
      "and faces:", extra, flush=True)

T = [t for t in product(range(4),repeat=6)
     if all(t[i] <= 1+max(t[:i],default=-1) for i in rim)]
W = {}
num = 0
for t in T:
    for b in product(range(4),repeat=3):
        c = list(t+b+(0,)*6)
        if not all(good(NF,c,v) for v in S+X):
            continue
        num += 1
        for i in range(3):
            missing = set(range(4)) - {c[Q[i]],c[A[i]],c[B[i]]}
            assert len(missing)==1
            c[S[i]] = missing.pop()
        assert all(good(N,c,v) for v in range(15))
        W[t] = tuple(c)
print("Guard-feasible (canonical seam, labeled b) pairs:",num,
      "seams:",len(W),"all saturated on collar alone",flush=True)
assert len(W)==45

@lru_cache(None)
def disks(p,k,first):
    if len(p)==2:
        return ((),) if k==0 else ()
    out = []
    for i in range(1,len(p)-1):
        for a in range(k+1):
            for l in disks(p[:i+1],a,first):
                for r in disks(p[i:],k-a,first+a):
                    out.append(((p[0],p[i],p[-1]),)+l+r)
    if k:
        for rest in disks(p+(first,),k-1,first+1):
            if all(not(p[0] in f and p[-1] in f) for f in rest):
                out.append(((p[0],p[-1],first),)+rest)
    return tuple(out)

supported = np.array([t in W for t in T])
pop = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
for k in (2,3):
    colors = np.array([t+s for t in T for s in product(range(4),repeat=k)],
                      dtype=np.uint8)
    bits = np.ascontiguousarray((1 << colors).T)
    ids = np.repeat(np.arange(len(T),dtype=np.uint32),4**k)
    stats = []
    skipped = 0
    for fs in disks(rim,k,6):
        D = edges(fs)
        P = adj(D,6+k)
        def lift(v):
            return v if v<6 else v+9
        lifted = {edge(lift(u),lift(v)) for u,v in D}
        if lifted & E != cycle:
            skipped += 1
            continue
        closedfaces = F+extra+[tuple(map(lift,f)) for f in fs]
        assert all(d==2 for d in Counter(e for f in closedfaces for e in edges([f])).values())
        assert (15+k)-len(EF|lifted)+len(closedfaces)==2
        masks = [reduce(or_,(bits[w] for w in P[v])) for v in range(6+k)]
        ok = reduce(np.logical_and,(pop[masks[v]]>=min(3,len(P[v])) for v in range(6,6+k)))
        packed = ids << 24
        for i in rim:
            packed |= masks[i].astype(np.uint32) << (4*i)
        rows = np.unique(packed[ok])
        join_ids = rows >> 24
        join_ids = join_ids[supported[join_ids]]
        if not len(join_ids):
            print("EMPTY JOIN, cap faces:",fs,flush=True)
            raise AssertionError
        ix = np.flatnonzero(ok & supported[ids])[0]
        c = W[T[int(ids[ix])]] + tuple(map(int,colors[ix,6:]))
        G = adj(E|lifted,15+k)
        assert all(good(G,c,v) for v in range(15+k))
        stats.append((len(rows),len(join_ids),len(np.unique(join_ids))))
    print("k, disks, skipped, empty:",k,len(stats),skipped,0,
          "ranges (exact cap rows, joinable rows, joinable seams):",
          [(min(s),max(s)) for s in zip(*stats)],flush=True)
```
