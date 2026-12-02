```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22
import networkx as nx

# Retest the two empty proper-prefix tables on the ACTUAL disks, then
# attach every possible last strip. No face is forced rainbow unless
# marked; bare vertices are tested only on their open neighborhoods.
start = monotonic()
C = range(4)
pairs = tuple(combinations(C,2))
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def dih(n):
    return [tuple((a+j*d)%n for j in range(n)) for a in range(n) for d in (1,-1)]

@lru_cache(None)
def geometry(p,q):
    unique = set()
    for ones in combinations(range(p+q),p):
        for off in range(q):
            i,j,F = 0,off,[]
            for t in range(p+q):
                if t in ones:
                    F.append((i,(i+1)%p,p+j))
                    i=(i+1)%p
                else:
                    F.append((i,p+j,p+(j+1)%q))
                    j=(j+1)%q
            top = p+q
            fs = F+[(top,v,(v+1)%p) for v in range(p)]+[
                (top+1,p+v,p+(v+1)%q) for v in range(q)]
            if len({tuple(sorted(f)) for f in fs})!=len(fs): continue
            E = Counter(tuple(sorted(e)) for f in fs for e in combinations(f,2))
            if any(z!=2 for z in E.values()): continue
            N = [set() for _ in range(top+2)]
            for a,b in E: N[a].add(b); N[b].add(a)
            if min(map(len,N))<4 or any(len(N[a]&N[b])!=2 for a,b in E): continue
            unique.add(min(tuple(sorted(tuple(sorted(v if v<p else p+d[v-p] for v in f))
                               for f in F)) for d in dih(q)))
    return sorted(unique)

def disk(path):
    rim = tuple(range(5))
    n = 6
    faces = [(5,i,(i+1)%5) for i in range(5)]
    for p,q,g,perm in path:
        assert len(rim)==p
        outer = tuple(range(n,n+q))
        v = rim+outer
        faces.extend(tuple(v[j] for j in f) for f in geometry(p,q)[g])
        rim = tuple(outer[i] for i in dih(q)[perm])
        n += q
    sphere = faces+[(n,u,v) for u,v in zip(rim,rim[1:]+rim[:1])]
    E = Counter(tuple(sorted(e)) for f in sphere for e in combinations(f,2))
    assert len(E)==3*(n+1)-6 and set(E.values())=={2}
    N = [set() for _ in range(n+1)]
    for a,b in E: N[a].add(b); N[b].add(a)
    assert min(map(len,N))>=4 and all(len(N[a]&N[b])==2 for a,b in E)
    assert nx.check_planarity(nx.Graph(list(E)))[0]
    return faces,[sorted(q-{n}) for q in N[:n]],rim

def cover(path):
    F,N,rim = disk(path)
    n,h = len(N),len(F)
    U,H = (1<<n)-1,(1<<h)-1
    inc = [sum(1<<i for i,f in enumerate(F) if v in f) for v in range(n)]
    X = [tuple(range(4*v+1,4*v+5)) for v in range(n)]
    good = [4*n+1+v for v in range(n)]
    rainbow = [5*n+1+i for i in range(h)]
    clauses = list(X)+[(X[0][0],),(-X[1][2],),(-X[1][3],),(-X[2][3],)]
    for v in range(n):
        for c,d in pairs:
            clauses.append((-X[v][c],-X[v][d]))
            clauses.append([-good[v]]+[X[u][j] for u in N[v] for j in (c,d)])
    for i,f in enumerate(F):
        for u,v in combinations(f,2):
            for c in C: clauses.append((-rainbow[i],-X[u][c],-X[v][c]))
    with Minisat22(bootstrap_with=clauses) as s, Minisat22() as left:
        s.set_phases(good+rainbow)
        def fit(r,g):
            if not s.solve(assumptions=[rainbow[i] for i in bits(r)]+[good[v] for v in bits(g)]):
                return None
            m = s.get_model()
            col = [next(c for c,z in enumerate(xs) if m[z-1]>0) for xs in X]
            R = sum(1<<i for i,f in enumerate(F) if len({col[v] for v in f})==3)
            G = sum(1<<v for v in range(n) if len({col[u] for u in N[v]})>=3)
            assert R&r==r and G&g==g
            return col,R,G

        M = count = 0
        bare_proper = fit(H,U) is not None
        proper_prefix = fit(H,sum(1<<v for v in range(n) if v not in rim)) is not None
        while True:
            need = sum(1<<v for v in range(n) if not inc[v]&M)
            w = fit(H,need)
            if w is None:
                w = fit(M,U)
                if w is None and need!=U: w=fit(M,need)
                if w is None:
                    G=nx.Graph()
                    G.add_edges_from((u,v) for u,row in enumerate(N) for v in row)
                    ok,rotation=nx.check_planarity(G)
                    assert ok
                    print("CANDIDATE",dict(path=path,rotation=rotation.get_data(),
                          rim=rim,faces=F,marked=[F[i] for i in bits(M)]),flush=True)
                    raise SystemExit
                for i in list(bits(H^w[1])):
                    if not w[1] & (1<<i):
                        t=fit(w[1]|1<<i,w[2])
                        if t is not None: w=t
            for v in list(bits(U^w[2])):
                if not w[2] & (1<<v):
                    t=fit(w[1],w[2]|1<<v)
                    if t is not None: w=t
            col,R,G=w
            P=M
            for i in bits(M):
                q=P^(1<<i)
                if all(inc[v]&q for v in bits(U^G)): P=q
            assert P&M==P and M&R==M
            seen=[{col[u] for u in row} for row in N]
            for i in bits(P):
                z,=set(C)-{col[u] for u in F[i]}
                for u in F[i]: seen[u].add(z)
            assert all(len(q)>=min(3,len(row)) for q,row in zip(seen,N))
            count+=1
            left.add_clause([-(i+1) for i in bits(P)]+[i+1 for i in bits(H^R)])
            if not left.solve(): return n,h,count,bare_proper,proper_prefix
            M=sum(1<<(z-1) for z in left.get_model() if z>0)

common = [(5,4,2,0),(4,5,29,1),(5,5,66,2)]
gaps = [common+[(5,4,10,0)],common+[(5,5,19,0)]]
for path in gaps:
    print("empty proper-prefix example: vertices,faces,intervals,bare proper,internal-only proper",
          cover(path),flush=True)

for path in gaps:
    p=path[-1][1]
    for q in (4,5):
        stats=Counter()
        for g in range(len(geometry(p,q))):
            n,h,k,b,t=cover(path+[(p,q,g,0)])
            stats["disks"]+=1
            stats["mask instances"]+=1<<h
            stats["intervals"]+=k
            stats["max intervals"]=max(stats["max intervals"],k)
            stats["proper bare witnesses"]+=b
            stats["proper internal witnesses"]+=t
        print("last strip",(p,q),"vertices/faces",(n,h),dict(stats),
              "seconds",round(monotonic()-start,2),flush=True)
```


