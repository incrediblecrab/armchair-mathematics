```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random
from time import monotonic
from pysat.solvers import Minisat22, Glucose3

def E(t):
    return combinations(sorted(t), 2)

def incidence(F):
    d = defaultdict(list)
    for t in sorted(F):
        for e in E(t):
            d[e].append(t)
    return d

def disk(n,b,R):
    F = {tuple(sorted((b,i,(i+1)%b))) for i in range(b)}
    for v in range(b+1,n):
        t = R.choice(sorted(F))
        F.remove(t)
        F.update(tuple(sorted((*e,v))) for e in E(t))
    for _ in range(5*n):
        d = incidence(F)
        opts = []
        for e,ts in d.items():
            if len(ts)==2:
                p,q = sorted(next(x for x in t if x not in e) for t in ts)
                if (p,q) not in d:
                    opts.append((e,ts,p,q))
        if not opts:
            break
        e,ts,p,q = R.choice(opts)
        F.difference_update(ts)
        F.update(tuple(sorted((v,p,q))) for v in e)
    return F

def test_sets(n,b,F,N,R):
    # Concentrate on connected U where at least two vertices actually need
    # a color from inside U. Include adjacent uncovered boundary vertices.
    V = set(range(n))
    pools = defaultdict(set)
    for trial in range(420):
        U = {R.randrange(b)}
        while len(U)<min(10,n-6):
            frontier = sorted(set.union(*(N[v] for v in U))-U)
            if not frontier:
                break
            v = min(frontier,key=lambda v:R.random()+0.12*len(N[v]-U))
            U.add(v)
            if len(U)<3:
                continue
            needy = {v for v in U if len(N[v]-U)<min(3,len(N[v]))}
            if len(needy)<2:
                continue
            if set().union(*(t for t in F if U.isdisjoint(t))) != V-U:
                continue
            shared = any(len(N[v]&needy)>=2 for v in U)
            boundary_pair = any(i in U and (i+1)%b in U for i in range(b))
            pools[shared,boundary_pair,len(U)//3].add(tuple(sorted(U)))
    pools = [sorted(values) for _,values in sorted(pools.items(),reverse=True)]
    for pool in pools:
        R.shuffle(pool)
    for _ in range(4):
        for pool in pools:
            if pool:
                yield pool.pop()

def holes(d,U,N,R):
    us = set(U)
    needy = {v for v in U if len(N[v]-us)<min(3,len(N[v]))}
    important = set.union(*(N[v] for v in needy))-us
    near = set.union(*(N[v] for v in U))-us
    H = []
    for (a,b),ts in sorted(d.items()):
        if len(ts)!=2 or not all(us.isdisjoint(t) for t in ts):
            continue
        x,y = sorted(next(v for v in t if v not in (a,b)) for t in ts)
        h = (a,x,b,y)
        if near.intersection(h):
            H.append((h,frozenset(ts),set(h),{tuple(sorted((h[i],h[(i+1)%4]))) for i in range(4)}))
    buckets = defaultdict(list)
    for (h,A,P,L),(j,B,Q,M) in combinations(H,2):
        k = len(P&Q)
        if A&B or k>2 or (k==2 and not L&M):
            continue
        t = len(P&important)
        u = len(Q&important)
        score = 1.1*min(t,u)+0.3*(t+u)+R.uniform(0,2.4)
        buckets[k].append((score,h,j,A|B))
    for k in sorted(buckets):
        for _,h,j,removed in sorted(buckets[k],reverse=True)[:2]:
            yield k,(h,j),removed

def X(v,c):
    return 4*v+c+1

def relation(n,N,U,guards,H):
    C = []
    for v in range(n):
        C.append([X(v,c) for c in range(4)])
        C.extend([-X(v,c),-X(v,d)] for c,d in combinations(range(4),2))
    inequalities = {e for t in guards for e in E(t)}
    for h in H:
        inequalities.update(tuple(sorted((h[i],h[(i+1)%4]))) for i in range(4))
    for v,w in inequalities:
        C.extend([-X(v,c),-X(w,c)] for c in range(4))
    use = 4*n+1
    for v in U:
        t = min(len(N[v]),3)
        if t:
            for small in combinations(range(4),t-1):
                C.append([-use]+[X(w,c) for w in N[v] for c in range(4) if c not in small])
    flags = []
    for h in H:
        for a,b in ((h[0],h[2]),(h[1],h[3])):
            z = use+len(flags)+1
            flags.append(z)
            for c in range(4):
                C.extend(([-z,-X(a,c),X(b,c)],[z,-X(a,c),-X(b,c)]))
    C += [[X(H[0][0],0)],[X(H[0][1],1)]]
    full = relaxed = 0
    with Minisat22(bootstrap_with=C) as S:
        for i in range(16):
            q = [-z if i&bit else z for z,bit in zip(flags,(8,4,2,1))]
            if S.solve([use]+q):
                full |= 1<<i
                relaxed |= 1<<i
            elif S.solve([-use]+q):
                relaxed |= 1<<i
    return full,relaxed

@lru_cache(None)
def cells(mask):
    return frozenset((i,j) for i,j in product(range(4),repeat=2) if mask>>(4*i+j)&1)

@lru_cache(None)
def metrics(mask,relax):
    W,Z = cells(mask),cells(relax)
    I,J = {i for i,j in W},{j for i,j in W}
    same = I=={i for i,j in Z} and J=={j for i,j in Z}
    best = None
    # An even filling forbids D. An odd filling forbids C or B,
    # according to its pole orientation. Thus there are nine distinct tests.
    for f,g in product((1,2,3),repeat=2):
        ok = {(i,j) for i,j in W if i!=f and j!=g}
        if not ok:
            return ("MISS",f,g,bool(I-{f}) and bool(J-{g}))
        before = sum(i!=f and j!=g for i,j in Z)
        score = (-len(ok), min(len(I-{f}),len(J-{g})),
                 before>len(ok) and same, before-len(ok),len(I)*len(J)-len(W))
        if best is None or score>best[0]:
            best = (score,f,g)
    return ("OK",best,len(W)<len(I)*len(J),same)

def types(mask):
    return " ".join("ABCD"[i]+"ABCD"[j] for i,j in sorted(cells(mask)))

def assemble(n,F,H,U,f,g):
    faces = []
    def put(t,guard):
        nonlocal n
        if guard:
            faces.extend(tuple(sorted((*e,n))) for e in E(t))
            n += 1
        else:
            faces.append(tuple(sorted(t)))
    for t in sorted(F):
        put(t,set(U).isdisjoint(t))
    for h,forbid in zip(H,(f,g)):
        o = int(forbid==1)
        a,x,b,y = h[o:]+h[:o]
        m = 2 if forbid==3 else 3
        path = [x]+list(range(n,n+m-1))+[y]
        n += m-1
        for v,w in zip(path,path[1:]):
            put((a,v,w),True)
            put((b,v,w),True)
    return n,sorted(faces)

def check(n,b,F):
    d = incidence(F)
    assert len(set(F))==len(F) and n-len(d)+len(F)==1
    assert {e for e,ts in d.items() if len(ts)==1}=={
        tuple(sorted((i,(i+1)%b))) for i in range(b)}
    assert all(len(ts)<=2 for ts in d.values())
    N = [set() for _ in range(n)]
    for a,b_ in d:
        N[a].add(b_)
        N[b_].add(a)
    def bit(v,k):
        return 3*v+k+1
    C = []
    for v,ns in enumerate(N):
        a,b_,z = [bit(v,k) for k in range(3)]
        C.extend(([a,b_,-z],[-a,-b_,-z],[a,-b_,z],[-a,b_,z]))
        if len(ns)>=3:
            for k in range(3):
                C.extend(([bit(w,k) for w in ns],[-bit(w,k) for w in ns]))
        elif len(ns)==2:
            for c in range(4):
                C.append([(-1 if c>>k&1 else 1)*bit(w,k) for w in ns for k in (0,1)])
    with Glucose3(bootstrap_with=C,with_proof=True) as S:
        if not S.solve():
            proof = S.get_proof()
            print("UNRESTRICTED UNSAT",len(proof),"proof lines",flush=True)
            return
        M = set(S.get_model())
        colors = [int(bit(v,0) in M)+2*int(bit(v,1) in M) for v in range(n)]
        seen = [len({colors[w] for w in ns}) for ns in N]
        assert all(k>=min(3,len(ns)) for k,ns in zip(seen,N))
        print("unrestricted SAT",n,"vertices","".join(map(str,colors)),
              "neighbor-color counts",sorted(Counter(seen).items()),flush=True)

def main():
    start = monotonic()
    counts,geo,sizes,closest = Counter(),Counter(),Counter(),Counter()
    best = None
    for rep in range(180):
        n = (16,20,24,28,32)[rep%5]
        b = min(n-3,7+(rep//5)%9)
        R = Random(919013+7919*rep)
        F = disk(n,b,R)
        d = incidence(F)
        N = [set() for _ in range(n)]
        for a,c in d:
            N[a].add(c)
            N[c].add(a)
        counts["disks"] += 1
        for U in test_sets(n,b,F,N,R):
            marked = {t for t in F if set(U).isdisjoint(t)}
            for geom,H,removed in holes(d,U,N,R):
                assert removed<=marked
                full,relax = relation(n,N,U,marked-removed,H)
                met = metrics(full,relax)
                counts["frames_with_U"] += 1
                geo[geom] += 1
                sizes[len(U)] += 1
                if met[0]=="MISS":
                    _,f,g,both = met
                    nv,faces = assemble(n,F-removed,H,U,f,g)
                    print("MISS",dict(base=sorted(F),outer=list(range(b)),holes=H,U=U,
                          forbidden=("ABCD"[f],"ABCD"[g]),unrestricted_marginals=both,
                          types=types(full),relaxed=types(relax),bounded_facial_walks=faces),
                          flush=True)
                    check(nv,b,faces)
                    return
                _,(score,f,g),cor,same = met
                counts["nonproduct"] += cor
                counts["U_strictly_shrinks_support"] += full!=relax
                counts["U_shrinks_only_joint_not_marginals"] += full!=relax and same
                closest[-score[0]] += 1
                rank = (score,-n,-len(U))
                if best is None or rank>best[0]:
                    best = (rank,n,b,F,H,removed,U,f,g,full,relax)
        if monotonic()-start>235:
            break
    print("counts",dict(counts),"by shared rim vertices",sorted(geo.items()),
          "by |U|",sorted(sizes.items()),"minimum surviving joint types over nine tests",
          sorted(closest.items()),flush=True)
    if best:
        rank,n,b,F,H,removed,U,f,g,full,relax = best
        print("closest",dict(score=rank,base_faces=sorted(F),outer=list(range(b)),
              holes=H,U=U,forbidden=("ABCD"[f],"ABCD"[g]),types=types(full),
              without_U_thresholds=types(relax)),flush=True)
        nv,faces = assemble(n,F-removed,H,U,f,g)
        check(nv,b,faces)
main()
```
