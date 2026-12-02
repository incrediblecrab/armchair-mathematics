```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

# Exhaust all disks with 2, 3, or 4 strictly interior vertices, up to the
# verified fan-word reduction. Enumerate plane interior cores, not spheres
# of bounded order: this allows arbitrary original rim lengths.
start = monotonic()
pairs = tuple(combinations(range(4),2))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def cyclic(w,i,j):
    p = len(w)
    return tuple(w[(i+a)%p] for a in range((j-i)%p+1))

def cores(k):
    for g in nx.graph_atlas_g():
        if len(g)!=k or not nx.is_connected(g): continue
        E = {tuple(sorted(e)) for e in g.edges()}
        tri = {t for t in combinations(range(k),3)
               if all(e in E for e in combinations(t,2))}
        aut = [p for p in permutations(range(k))
               if all(tuple(sorted((p[u],p[v]))) in E for u,v in E)]
        orders = []
        for v in range(k):
            row = sorted(g[v])
            orders.append([(row[0],)+q for q in permutations(row[1:])])
        seen = set()
        for rot in product(*orders):
            unused = {(v,u) for v,row in enumerate(rot) for u in row}
            faces = []
            while unused:
                dart = min(unused)
                u,v = dart
                walk = []
                while (u,v) in unused:
                    unused.remove((u,v))
                    walk.append(u)
                    u,v = v,rot[v][(rot[v].index(u)+1)%len(rot[v])]
                assert (u,v)==dart
                faces.append(tuple(walk))
            if len(faces)!=2-k+len(E): continue
            for i,w in enumerate(faces):
                inside = faces[:i]+faces[i+1:]
                if any(len(f)!=3 for f in inside): continue
                if {tuple(sorted(f)) for f in inside}!=tri: continue
                p = len(w)
                dihedral = set(tuple((j+s*a)%p for a in range(p))
                               for j in range(p) for s in (1,-1))
                key = min(tuple(pm[w[j]] for j in d) for pm in aut for d in dihedral)
                if key in seen: continue
                seen.add(key)
                sym = [d for d in dihedral if any(all(pm[w[j]]==w[d[j]]
                                             for j in range(p)) for pm in aut)]
                yield tuple(sorted(tri)),w,sym

def data(k,tri,w,cut,L):
    r = sum(L)
    if r<4: return None
    F = list(tri)
    off = 0
    for i,a in enumerate(cut):
        h = w[a]
        for j in range(off,off+L[i]):
            F.append((h,k+j,k+(j+1)%r))
        off += L[i]
        arc = cyclic(w,a,cut[(i+1)%len(cut)])
        F.extend((u,v,k+off%r) for u,v in zip(arc,arc[1:]))
    n = k+r
    allfaces = F+[(n,k+i,k+(i+1)%r) for i in range(r)]
    E = Counter(tuple(sorted((u,v))) for f in allfaces for u,v in combinations(f,2))
    if any(len(set(f))!=3 for f in allfaces) or any(t!=2 for t in E.values()): return None
    if len({tuple(sorted(f)) for f in allfaces})!=len(allfaces): return None
    if len(allfaces)!=2*(n+1)-4: return None
    N = [set() for _ in range(n+1)]
    for u,v in E:
        N[u].add(v)
        N[v].add(u)
    if min(map(len,N))<4 or any(len(N[u]&N[v])!=2 for u,v in E): return None
    # Check local surface links in addition to the sphere Euler characteristic.
    links = [{} for _ in N]
    for f in allfaces:
        for i,v in enumerate(f):
            a,b = f[i-1],f[(i+1)%3]
            links[v].setdefault(a,set()).add(b)
            links[v].setdefault(b,set()).add(a)
    for v,l in enumerate(links):
        assert set(l)==N[v] and all(len(q)==2 for q in l.values())
        x = next(iter(l))
        component,stack = {x},[x]
        while stack:
            q = l[stack.pop()]-component
            component.update(q)
            stack.extend(q)
        assert component==N[v]
    return [sorted(q-{n}) for q in N[:-1]],F

def cover(N,F):
    n,h = len(N),len(F)
    U,H = (1<<n)-1,(1<<h)-1
    X = [list(range(4*v+1,4*v+5)) for v in range(n)]
    good = list(range(4*n+1,5*n+1))
    rainbow = list(range(5*n+1,5*n+h+1))
    clauses = list(X) + [[X[0][0]],[-X[1][2]],[-X[1][3]],[-X[2][3]]]
    inc = [0]*n
    for v in range(n):
        for c,d in pairs:
            clauses.append((-X[v][c],-X[v][d]))
            clauses.append([-good[v]]+[X[u][j] for u in N[v] for j in (c,d)])
    for i,f in enumerate(F):
        for u in f: inc[u] |= 1<<i
        for u,v in combinations(f,2):
            for c in range(4): clauses.append((-rainbow[i],-X[u][c],-X[v][c]))
    with Minisat22(bootstrap_with=clauses) as s, Minisat22() as uncovered:
        s.set_phases(good+rainbow)
        def fit(r,g):
            if not s.solve(assumptions=[rainbow[i] for i in bits(r)]+[good[v] for v in bits(g)]):
                return None
            m = s.get_model()
            col = [next(c for c,z in enumerate(xs) if m[z-1]>0) for xs in X]
            R = sum(1<<i for i,f in enumerate(F) if len({col[u] for u in f})==3)
            G = sum(1<<v for v,q in enumerate(N) if len({col[u] for u in q})>=3)
            assert R&r==r and G&g==g
            return col,R,G

        M = count = 0
        while True:
            need = sum(1<<v for v in range(n) if not inc[v]&M)
            w = fit(H,need)
            if w is None:
                w = fit(M,U)
                if w is None and need!=U: w = fit(M,need)
                if w is None: return None,[F[i] for i in bits(M)]
                for i in list(bits(H^w[1])):
                    if not w[1]&(1<<i):
                        t = fit(w[1]|1<<i,w[2])
                        if t is not None: w = t
            for v in list(bits(U^w[2])):
                if not w[2]&(1<<v):
                    t = fit(w[1],w[2]|1<<v)
                    if t is not None: w = t
            col,R,G = w
            P = M
            bad = list(bits(U^G))
            for i in bits(M):
                q = P^(1<<i)
                if all(inc[v]&q for v in bad): P=q
            assert P&M==P and M&R==M
            seen = [{col[u] for u in q} for q in N]
            for i in bits(P):
                z, = set(range(4))-{col[u] for u in F[i]}
                for u in F[i]: seen[u].add(z)
            assert all(len(q)>=3 for q in seen)
            count += 1
            if P==0 and R==H: return count,None
            uncovered.add_clause([-(i+1) for i in bits(P)]+[i+1 for i in bits(H^R)])
            if not uncovered.solve(): return count,None
            M = sum(1<<(z-1) for z in uncovered.get_model() if z>0)

for k in (2,3,4):
    stats = [0,0,0,0,0]
    maxrim = maxorder = ncore = ncut = 0
    outside = Counter()
    for tri,w,sym in cores(k):
        ncore += 1
        p = len(w)
        for mask in range(1,1<<p):
            cut = tuple(bits(mask))
            if len(cut)<2: continue
            def image(d): return sum(1<<d[j] for j in cut)
            if min(image(d) for d in sym)!=mask: continue
            if any(len(set(a))!=len(a) for i,j in zip(cut,cut[1:]+cut[:1])
                   for a in [cyclic(w,i,j)]): continue
            sub = {tuple(cut.index(d[j]) for j in cut) for d in sym if image(d)==mask}
            ncut += 1
            for L in product(range(1,5),repeat=len(cut)):
                if any(tuple(L[i] for i in d)<L for d in sub): continue
                graph = data(k,tri,w,cut,L)
                if graph is None: continue
                N,F = graph
                intervals,marked = cover(N,F)
                if intervals is None:
                    print("CANDIDATE",dict(k=k,core_faces=tri,outer_walk=w,cuts=cut,
                          lengths=L,adj=N,bounded_faces=F,marked=marked),flush=True)
                    raise SystemExit
                stats[0] += 1
                stats[1] += 1<<len(F)
                stats[2] += intervals
                stats[3] += intervals==1
                stats[4] = max(stats[4],intervals)
                maxrim = max(maxrim,sum(L))
                order = k+sum(L)+1
                maxorder = max(maxorder,order)
                if order>16: outside[order] += 1
    print("interior order",k,"plane cores",ncore,"cut orbits before validity filter",ncut,
          "disks/masks/intervals/single/max",stats,"max rim",maxrim,"max sphere order",maxorder,
          "disks beyond sphere order 16",sorted(outside.items()),"seconds",round(monotonic()-start,2),
          flush=True)
```
