```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic
import numpy as np
from pysat.solvers import Glucose3

def edges(t):
    return combinations(sorted(t), 2)

def incidence(F):
    d = defaultdict(list)
    for t in F:
        for e in edges(t):
            d[e].append(t)
    return d

def link(F, v):
    adj = defaultdict(list)
    for t in F:
        if v in t:
            a,b = (u for u in t if u != v)
            adj[a].append(b)
            adj[b].append(a)
    a = min(adj)
    walk = [a, min(adj[a])]
    while True:
        p,x = walk[-2:]
        y = next(z for z in adj[x] if z != p)
        if y == a:
            assert len(walk) == len(adj)
            return walk
        walk.append(y)

def canonical(F, root=None):
    n = max(max(t) for t in F)+1
    opp = [[0]*n for _ in range(n)]
    deg = [0]*n
    for a,b,c in F:
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            opp[x][y] += z
            opp[y][x] += z
            deg[x] += 1
    starts = [p for t in F for p in permutations(t) if root is None or p[0]==root]
    key = lambda p: (deg[p[0]],deg[p[1]],deg[p[2]])
    least = min(map(key,starts))
    best = None
    for a,b,c in starts:
        if key((a,b,c)) != least:
            continue
        labels = {a:0,b:1,c:2}
        queue = [(a,b,c)]
        visited = {(1<<a)|(1<<b)|(1<<c)}
        for u,v,w in queue:
            for x,y,z in ((u,v,w),(v,w,u),(w,u,v)):
                k = opp[x][y]-z
                face = (1<<x)|(1<<y)|(1<<k)
                if face not in visited:
                    visited.add(face)
                    if k not in labels:
                        labels[k] = len(labels)
                    queue.append((y,x,k))
        assert len(visited)==len(F)
        code = tuple(sorted((1<<labels[x])|(1<<labels[y])|(1<<labels[z]) for x,y,z in F))
        if best is None or code < best:
            best = code
    return best

def expand(level, n):
    # Inverse of contracting a sphere edge with just two common neighbors.
    new = {}
    for F in level:
        for v in range(n):
            L = link(F,v)
            for i,j in combinations(range(len(L)),2):
                moved = {tuple(sorted((v,L[k],L[k+1]))) for k in range(i,j)}
                A = (F-moved) | {tuple(sorted((n,*(x for x in t if x!=v)))) for t in moved}
                A |= {tuple(sorted((v,n,z))) for z in (L[i],L[j])}
                code = canonical(A)
                if code not in new:
                    new[code] = A
    return list(new.values())

def disks(level,n):
    # Coning the outer boundary is inverse to deleting the distinguished vertex.
    for sphere in level:
        used = set()
        for v in range(n+1):
            code = canonical(sphere,v)
            if code in used:
                continue
            used.add(code)
            ren = lambda x: x-int(x>v)
            yield (tuple(sorted(tuple(ren(x) for x in t) for t in sphere if v not in t)),
                   tuple(ren(x) for x in link(sphere,v)))

def tables(n):
    rows = []
    def visit(a,m):
        if len(a)==n:
            rows.append(a)
        else:
            for x in range(min(3,m+1)+1):
                visit(a+(x,),max(m,x))
    visit((0,),0)
    A = np.asarray(rows,dtype=np.uint8)
    pack = lambda x: int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
    one = (1<<len(A))-1
    eq = [[pack(A[:,x]==A[:,y]) for y in range(n)] for x in range(n)]
    rainbow = {t: one & ~(eq[a][b]|eq[a][c]|eq[b][c])
               for t in combinations(range(n),3) for a,b,c in [t]}
    lut = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    powers = np.left_shift(np.uint8(1),A)
    good = [one]*(1<<n)
    for mask in range(1,1<<n):
        if mask.bit_count()>=2:
            vs = [v for v in range(n) if mask>>v&1]
            seen = np.bitwise_or.reduce(powers[:,vs],axis=1)
            good[mask] = pack(lut[seen]>=min(3,len(vs)))
    return one,eq,rainbow,good

@lru_cache(None)
def metrics(M):
    W = [(i,j) for i,j in product(range(4),repeat=2) if M>>(4*i+j)&1]
    I,J = {i for i,j in W},{j for i,j in W}
    tests = []
    for f,g in product((1,2,3),repeat=2):
        survivors = sum(i!=f and j!=g for i,j in W)
        projected = len(I-{f})*len(J-{g})
        tests.append((survivors,-projected,f,g))
    return min(tests),len(W)<len(I)*len(J),I,J

def letters(M):
    return " ".join("ABCD"[i]+"ABCD"[j] for i,j in product(range(4),repeat=2)
                    if M>>(4*i+j)&1)

def filled(n,T,H,U,f,g):
    faces = []
    def add(t,guard):
        nonlocal n
        if guard:
            faces.extend(tuple(sorted((*e,n))) for e in edges(t))
            n += 1
        else:
            faces.append(tuple(t))
    for t in sorted(T):
        add(t,U.isdisjoint(t))
    for h,forbid in zip(H,(f,g)):
        o = int(forbid==1)
        a,x,b,y = h[o:]+h[:o]
        m = 2 if forbid==3 else 3
        path = [x]+list(range(n,n+m-1))+[y]
        n += m-1
        for v,w in zip(path,path[1:]):
            for pole in (a,b):
                add((pole,v,w),True)
    return n,sorted(faces)

def independent(n,F,outer):
    d = incidence(F)
    assert len(set(F))==len(F) and n-len(d)+len(F)==1
    assert {e for e,ts in d.items() if len(ts)==1} == {
        tuple(sorted((v,outer[i-1]))) for i,v in enumerate(outer)}
    assert all(len(ts)<=2 for ts in d.values())
    N = [set() for _ in range(n)]
    for v,w in d:
        N[v].add(w)
        N[w].add(v)
    X = lambda v,c: 1+4*v+c
    C = []
    for v,ns in enumerate(N):
        C.append([X(v,c) for c in range(4)])
        C.extend([-X(v,c),-X(v,k)] for c,k in combinations(range(4),2))
        t = min(3,len(ns))
        if t:
            for small in combinations(range(4),t-1):
                C.append([X(w,c) for w in ns for c in range(4) if c not in small])
    with Glucose3(bootstrap_with=C,with_proof=True) as S:
        if not S.solve():
            proof = S.get_proof()
            print("UNRESTRICTED UNSAT",n,"vertices",len(C),"clauses",
                  len(proof),"proof lines; bounded facial walks:",F,flush=True)
            return False
        model = set(S.get_model())
        colors = [next(c for c in range(4) if X(v,c) in model) for v in range(n)]
        seen = [len({colors[w] for w in ns}) for ns in N]
        assert all(k>=min(3,len(ns)) for k,ns in zip(seen,N))
        print("unrestricted SAT",n,"vertices","".join(map(str,colors)),
              "neighbor-color counts",sorted(Counter(seen).items()),flush=True)
        return True

def main():
    start = monotonic()
    sphere_counts = {4:1,5:1,6:2,7:5,8:14,9:50,10:233}
    level = [set(combinations(range(4),3))]
    best = None
    grand = Counter()
    for n in range(3,10):
        assert len(level)==sphere_counts[n+1]
        one,eq,rainbow,good = tables(n)
        cnt,geom,sizes,tight = Counter(),Counter(),Counter(),Counter()
        complete = True
        for F,outer in disks(level,n):
            if monotonic()-start>242:
                complete = False
                break
            cnt["disks"] += 1
            d = incidence(F)
            N = [0]*n
            for a,b in d:
                N[a] |= 1<<b
                N[b] |= 1<<a
            allv = (1<<n)-1
            tmask = {t:sum(1<<v for v in t) for t in F}
            hs = []
            for (a,b),ts in sorted(d.items()):
                if len(ts)!=2:
                    continue
                x,y = sorted(next(v for v in t if v not in (a,b)) for t in ts)
                h = (a,x,b,y)
                rim = sum(1<<v for v in h)
                adj = one & ~(eq[a][x]|eq[a][y]|eq[b][x]|eq[b][y])
                D = [adj & (eq[a][b] if i<2 else ~eq[a][b])
                       & (eq[x][y] if i%2==0 else ~eq[x][y]) for i in range(4)]
                hs.append((h,rim,frozenset(ts),D))
            Ug = {0:one}
            def uthresh(u):
                if u not in Ug:
                    lb = u&-u
                    Ug[u] = uthresh(u^lb)&good[N[lb.bit_length()-1]]
                return Ug[u]
            for (h,A,fa,D),(j,B,fb,Z) in combinations(hs,2):
                if fa&fb:
                    continue
                cnt["hole_pairs"] += 1
                H = (h,j)
                rim = A|B
                T = tuple(t for t in F if t not in fa and t not in fb)
                marks = [(tmask[t],rainbow[t]) for t in T]
                Q = [(1<<(4*i+k),D[i]&Z[k]) for i,k in product(range(4),repeat=2) if D[i]&Z[k]]
                free = allv^rim
                u = free
                while True:
                    cov,P = rim,one
                    for t,z in marks:
                        if not t&u:
                            cov |= t
                            P &= z
                    if cov|u==allv:
                        P1 = P&uthresh(u)
                        M = sum(bit for bit,z in Q if z&P1)
                        R = M if P1==P else sum(bit for bit,z in Q if z&P)
                        (left,negpred,f,g),cor,I,J = metrics(M)
                        _,_,Ir,Jr = metrics(R)
                        cnt["retained"] += 1
                        cnt["nonproduct"] += cor
                        cnt["threshold_loss"] += M!=R
                        cnt["joint_only_loss"] += M!=R and I==Ir and J==Jr
                        geom[(A&B).bit_count()] += 1
                        sizes[u.bit_count()] += 1
                        tight[left] += 1
                        if left==0:
                            U = {v for v in range(n) if u>>v&1}
                            print("MISS",dict(n=n,outer=outer,base=F,holes=H,U=sorted(U),
                                  forbidden=("ABCD"[f],"ABCD"[g]),types=letters(M),
                                  relaxed=letters(R),product_survivors=-negpred),flush=True)
                            nv,faces = filled(n,T,H,U,f,g)
                            independent(nv,faces,outer)
                            return
                        if M!=R and cor and u:
                            rank = (I==Ir and J==Jr,-left,-negpred,
                                    (R^M).bit_count(),-n,-u.bit_count())
                            if best is None or rank>best[0]:
                                best = rank,n,F,outer,H,T,u,f,g,M,R
                    if not u:
                        break
                    u = (u-1)&free
        print("n",n,"complete",complete,"sphere classes",len(level),dict(cnt),
              "shared corners",sorted(geom.items()),"|U|",sorted(sizes.items()),
              "fewest surviving joint types",sorted(tight.items()),flush=True)
        grand.update(cnt)
        if not complete or n==9:
            break
        level = expand(level,n+1)
    print("aggregate (including any reported partial level)",dict(grand),flush=True)
    if best:
        rank,n,F,outer,H,T,u,f,g,M,R = best
        U = {v for v in range(n) if u>>v&1}
        print("correlation witness",dict(rank=rank,base_faces=F,outer=outer,holes=H,
              U=sorted(U),forbidden=("ABCD"[f],"ABCD"[g]),types=letters(M),
              without_thresholds=letters(R)),flush=True)
        nv,faces = filled(n,T,H,U,f,g)
        independent(nv,faces,outer)
main()
```
