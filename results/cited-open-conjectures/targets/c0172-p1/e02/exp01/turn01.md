```python
from itertools import combinations, product
from collections import defaultdict, Counter
from functools import lru_cache
from random import Random
from pysat.solvers import Minisat22, Glucose3
import hashlib

def edges(t):
    return combinations(sorted(t), 2)

def incidence(F):
    d = defaultdict(list)
    for t in sorted(F):
        for e in edges(t):
            d[e].append(t)
    return d

def disk(n, b, rng):
    F = {tuple(sorted((i, (i+1) % b, b))) for i in range(b)}
    for v in range(b+1, n):
        t = rng.choice(sorted(F))
        F.remove(t)
        F.update(tuple(sorted((*e, v))) for e in edges(t))
    for _ in range(5*n):
        d = incidence(F)
        flips = []
        for e, ts in sorted(d.items()):
            if len(ts) == 2:
                p, q = sorted(next(x for x in t if x not in e) for t in ts)
                if (p, q) not in d:
                    flips.append((e, ts, p, q))
        if not flips:
            break
        e, ts, p, q = rng.choice(flips)
        F.difference_update(ts)
        F.update(tuple(sorted((v, p, q))) for v in e)
    return F

def frames(F, b, rng):
    H = []
    for (a, c), ts in sorted(incidence(F).items()):
        if len(ts) == 2:
            x, y = sorted(next(v for v in t if v not in (a, c)) for t in ts)
            H.append(((a, x, c, y), frozenset(ts)))
    buckets = defaultdict(list)
    for (h, f), (j, g) in combinations(H, 2):
        k = len(set(h) & set(j))
        if k <= 1 and f.isdisjoint(g):
            buckets[k, min(h+j) >= b].append((h, j, F-f-g))
    for key in sorted(buckets):
        yield from rng.sample(buckets[key], min(2, len(buckets[key])))

def X(v, c):
    return 4*v+c+1

def frame_solver(n, T, H):
    rims = set().union(*H)
    free = sorted(set(range(n))-rims)
    N = [set() for _ in range(n)]
    clauses = []
    def neq(a, b, relax=()):
        for c in range(4):
            clauses.append([*relax, -X(a,c), -X(b,c)])
    def edge(a, b):
        N[a].add(b)
        N[b].add(a)
    for v in range(n):
        clauses.append([X(v,c) for c in range(4)])
        clauses.extend([-X(v,c), -X(v,k)] for c,k in combinations(range(4),2))
    Uflag = {v: 4*n+1+i for i,v in enumerate(free)}
    for t in T:
        relax = [Uflag[v] for v in t if v in Uflag]
        for a,b in edges(t):
            edge(a,b)
            neq(a,b,relax)
    eq = []
    top = 4*n+len(free)
    for h in H:
        for i in range(4):
            a,b = h[i],h[(i+1)%4]
            edge(a,b)
            neq(a,b)
        diag = []
        for a,b in ((h[0],h[2]), (h[1],h[3])):
            top += 1
            diag.append(top)
            for c in range(4):
                clauses.extend(([-top,-X(a,c),X(b,c)], [top,-X(a,c),-X(b,c)]))
        eq.append(diag)
    for v in free:
        t = min(len(N[v]),3)
        if t:
            for allowed in combinations(range(4),t-1):
                clauses.append([-Uflag[v]] + [X(w,c) for w in N[v]
                                               for c in range(4) if c not in allowed])
    clauses.extend(([X(H[0][0],0)], [X(H[0][1],1)]))
    queries = []
    for i,j in product(range(4),repeat=2):
        queries.append([var if not (typ & bit) else -var
                        for typ, ds in zip((i,j),eq) for bit,var in zip((2,1),ds)])
    return Minisat22(bootstrap_with=clauses), free, Uflag, queries

@lru_cache(None)
def profiles(mask):
    words = [(i,j) for i,j in product(range(4),repeat=2) if mask >> (4*i+j) & 1]
    result = []
    for r,s in product(range(2),repeat=2):
        swap = (0,2,1,3)
        W = [(swap[i] if r else i, swap[j] if s else j) for i,j in words]
        parity = ((0,1),(0,1),(0,),(1,))
        rects = {sum(1 << (2*p+q) for p in parity[i] for q in parity[j]) for i,j in W}
        cover = 0
        steps = {0:0}
        for z in rects:
            cover |= z
            for k,v in list(steps.items()):
                steps[k|z] = min(steps.get(k|z,5),v+1)
        correlated = len(W) < len({i for i,j in W})*len({j for i,j in W})
        result.append((r,s,tuple("ABCD"[i]+"ABCD"[j] for i,j in sorted(W)),
                       cover,steps.get(15,5),correlated))
    return result

def assemble(n, T, H, U, orientation, parities):
    faces = []
    nxt = n
    def add(t, guard):
        nonlocal nxt
        if guard:
            faces.extend(tuple(sorted((*e,nxt))) for e in edges(t))
            nxt += 1
        else:
            faces.append(tuple(sorted(t)))
    for t in sorted(T):
        add(t, set(t).isdisjoint(U))
    for h,o,p in zip(H,orientation,parities):
        a,x,b,y = h[o:] + h[:o]
        path = [x]+list(range(nxt,nxt+1+p))+[y]
        nxt += 1+p
        for v,w in zip(path,path[1:]):
            for pole in (a,b):
                add((pole,v,w),True)
    return nxt,sorted(faces)

def independent(n,b,F):
    # With binary colors, a set has size >=3 iff neither bit nor their XOR is constant.
    d = incidence(F)
    assert len(set(F)) == len(F) and n-len(d)+len(F) == 1
    assert {e for e,ts in d.items() if len(ts)==1} == {
        tuple(sorted((i,(i+1)%b))) for i in range(b)}
    assert all(len(ts) in (1,2) for ts in d.values())
    N = [set() for _ in range(n)]
    for v,w in d:
        N[v].add(w)
        N[w].add(v)
    C = []
    def bit(v,k):
        return 3*v+k+1
    for v,ns in enumerate(N):
        a,k,z = [bit(v,i) for i in range(3)]
        C.extend(([a,k,-z],[-a,-k,-z],[a,-k,z],[-a,k,z]))
        if len(ns)>=3:
            for i in range(3):
                C.extend(([bit(w,i) for w in ns],[-bit(w,i) for w in ns]))
        elif len(ns)==2:
            for c in range(4):
                C.append([bit(w,i)*(-1 if c>>i&1 else 1) for w in ns for i in range(2)])
    with Glucose3(bootstrap_with=C,with_proof=True) as S:
        if not S.solve():
            proof = S.get_proof()
            return ("UNSAT",len(proof),hashlib.sha256("\n".join(proof).encode()).hexdigest())
        m = set(S.get_model())
        colors = [int(bit(v,0) in m)+2*int(bit(v,1) in m) for v in range(n)]
        seen = [len({colors[w] for w in ns}) for ns in N]
        assert all(k>=min(3,len(ns)) for k,ns in zip(seen,N))
        return ("SAT","".join(map(str,colors)),dict(sorted(Counter(seen).items())))

def run():
    totals = Counter()
    by_u, by_geom, by_cover = Counter(), Counter(), Counter()
    best = None
    for n in (16,20,24):
        for rep in range(12):
            b = 5+rep%5
            rng = Random(260103+1000*n+rep)
            F = disk(n,b,rng)
            totals["disks"] += 1
            for h,j,T in frames(F,b,rng):
                H = (h,j)
                S,free,uf,queries = frame_solver(n,T,H)
                totals["hole_pairs"] += 1
                rims = set(h+j)
                with S:
                    for size in range(1,4 if n==16 else 3):
                        for U in combinations(free,size):
                            covered = rims.union(*(t for t in T if set(t).isdisjoint(U)))
                            if len(covered)+size != n:
                                continue
                            fixed = [u if v in U else -u for v,u in uf.items()]
                            mask = sum(1<<i for i,q in enumerate(queries) if S.solve(fixed+q))
                            totals["retained"] += 1
                            by_u[size] += 1
                            by_geom[len(set(h)&set(j)),min(h+j)>=b] += 1
                            for r,s,W,cover,k,corr in profiles(mask):
                                totals["oriented"] += 1
                                totals["nonproduct_type_support"] += corr
                                by_cover[k] += 1
                                if cover != 15:
                                    p,q = next((p,q) for p,q in product(range(2),repeat=2)
                                               if not (cover>>(2*p+q)&1))
                                    nv,faces = assemble(n,T,H,U,(r,s),(p,q))
                                    print("MISS",dict(n=n,b=b,base=sorted(F),holes=H,U=U,
                                          orientation=(r,s),types=W,parities=(p,q),outer=list(range(b)),
                                          vertices=nv,bounded_facial_walks=faces,
                                          independent=independent(nv,b,faces)),flush=True)
                                    return
                                score = (k,-len(W),corr,-n,-size)
                                if best is None or score>best[0]:
                                    best = (score,n,b,F,H,T,U,r,s,W)
    print("counts",dict(totals),"by |U|",sorted(by_u.items()),
          "by (shared corners, both rims strictly interior)",sorted(by_geom.items()),
          "by minimum joint words needed to cover all four parity pairs",sorted(by_cover.items()))
    if best:
        _,n,b,F,H,T,U,r,s,W = best
        print("most restrictive example",dict(n=n,outer=list(range(b)),base_faces=sorted(F),
              holes=H,U=U,orientation=(r,s),joint_types=W))
        # Recover literal joint rim words modulo one simultaneous color permutation.
        S,_,uf,_ = frame_solver(n,T,H)
        V = list(dict.fromkeys(H[0]+H[1]))
        orb = set()
        with S:
            fixed = [u if v in U else -u for v,u in uf.items()]
            while S.solve(fixed):
                M = set(S.get_model())
                c = {v:next(i for i in range(4) if X(v,i) in M) for v in V}
                ren = {}
                word = []
                for h,o in zip(H,(r,s)):
                    for v in h[o:]+h[:o]:
                        word.append(ren.setdefault(c[v],len(ren)))
                orb.add("".join(map(str,word)))
                S.add_clause([-X(v,c[v]) for v in V])
        print("literal joint orbits",len(orb),sorted(orb)[:24])
        for p,q in product(range(2),repeat=2):
            nv,faces = assemble(n,T,H,U,(r,s),(p,q))
            print("path lengths",2+p,2+q,"vertices",nv,"independent",independent(nv,b,faces))
run()
```
