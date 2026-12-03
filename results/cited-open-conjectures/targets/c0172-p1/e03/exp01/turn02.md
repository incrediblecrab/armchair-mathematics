```python
from collections import Counter, defaultdict
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Minisat22, Glucose3

# Exhaust the smallest order, rather than sampling masks. For a fixed
# uncovered set it suffices to test its most restrictive realizable marking.
n = 16
V = (1 << n) - 1
K = range(4)
start = monotonic()

def bitset(vs):
    return sum(1 << v for v in set(vs))

def members(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def pairs(f):
    return combinations(sorted(f), 2)

def components(S, N):
    while S:
        C = front = S & -S
        while front:
            ns = 0
            for v in members(front):
                ns |= N[v]
            front = ns & S & ~C
            C |= front
        yield C
        S ^= C

F = sorted([(0,1,2), (n-3,n-2,n-1)] +
           [(i,i+d,i+3) for i in range(n-3) for d in (1,2)])
inc = defaultdict(list)
for i,f in enumerate(F):
    for e in pairs(f):
        inc[e].append(i)
D = [set() for f in F]
for i,j in inc.values():
    D[i].add(j)
    D[j].add(i)
rev = [F.index(tuple(sorted(n-1-v for v in f))) for f in F]

def tripods():
    for c in range(len(F)):
        starts = sorted(D[c])
        arms = [(i,) for i in starts]
        chosen = {c,*starts}
        W = set().union(*(F[i] for i in chosen))
        if len(W) != 6 or any(len(chosen & D[i]) != 1 for i in starts):
            continue
        def rec(k,Q,W):
            if k == 3:
                if len({len(a) for a in arms}) == 3:
                    key = sorted(Q)
                    mirror = sorted(rev[i] for i in Q)
                    if key <= mirror:
                        yield c,tuple(arms),Q,1+(key!=mirror)
                return
            yield from rec(k+1,Q,W)
            old = arms[k]
            if len(old) < 4:
                for j in sorted(D[old[-1]]-Q):
                    if D[j]&Q == {old[-1]} and len(set(F[j])-W)==1:
                        arms[k] = old+(j,)
                        yield from rec(k,Q|{j},W.union(F[j]))
                        arms[k] = old
        yield from rec(0,chosen,W)

def outer(Q):
    cnt = Counter(e for i in Q for e in pairs(F[i]))
    A = defaultdict(list)
    for (a,b),m in cnt.items():
        if m==1:
            A[a].append(b)
            A[b].append(a)
    assert len(A)==len(Q)+2 and all(len(z)==2 for z in A.values())
    s = min(A)
    walk = [s,min(A[s])]
    while True:
        a,b = walk[-2:]
        w, = set(A[b])-{a}
        if w==s:
            break
        assert w not in walk
        walk.append(w)
    assert len(walk)==len(A)
    return tuple(walk)

def x(v,c):
    return 4*v+c+1

def onehot(k):
    return ([[x(v,c) for c in K] for v in range(k)] +
            [[-x(v,a),-x(v,b)] for v in range(k) for a,b in combinations(K,2)])

def stars(vs):
    vs = tuple(vs)
    t = min(3,len(vs))
    if t:
        for S in combinations(K,t-1):
            yield [x(w,c) for w in vs for c in K if c not in S]

def independent_check(boundary, holes, faces, marked, excluded):
    # Construct the actual filled graph without using any frame-SAT clauses.
    k = n
    triangles = []
    def add(f,guard):
        nonlocal k
        if guard:
            g = k
            k += 1
            triangles.extend((f[i-1],f[i],g) for i in range(3))
        else:
            triangles.append(tuple(f))
    for f in faces:
        add(f,f in marked)
    for h,e in zip(holes,excluded):
        if e==1:
            h = h[1:]+h[:1]
        a,p,b,q = h
        m = 2 if e==3 else 3
        path = [p]+list(range(k,k+m-1))+[q]
        k += m-1
        for u,v in zip(path,path[1:]):
            add((a,u,v),True)
            add((b,u,v),True)
    N = [set() for _ in range(k)]
    L = [defaultdict(list) for _ in range(k)]
    edgecount = Counter()
    for f in [boundary]+triangles:
        assert len(f)==len(set(f))
        for i,v in enumerate(f):
            a,b = f[i-1],f[(i+1)%len(f)]
            edgecount[tuple(sorted((v,b)))] += 1
            N[v].add(b)
            N[b].add(v)
            L[v][a].append(b)
            L[v][b].append(a)
    assert all(m==2 for m in edgecount.values())
    assert k-len(edgecount)+len(triangles)+1==2
    assert len(list(components((1<<k)-1,[bitset(s) for s in N])))==1
    for v in range(k):
        assert set(L[v])==N[v] and all(len(li)==2 for li in L[v].values())
        seen = set()
        todo = [next(iter(N[v]))]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(L[v][u])
        assert seen==N[v]
    clauses = onehot(k)
    for s in N:
        clauses.extend(stars(s))
    with Glucose3(bootstrap_with=clauses,with_proof=True) as sol:
        sat = sol.solve()
        print("FINAL unrestricted SAT",sat,"vertices",k,"edges",len(edgecount),
              "outer",boundary,"bounded facial walks",triangles,flush=True)
        if sat:
            model = sol.get_model()
            phi = [next(c for c in K if model[x(v,c)-1]>0) for v in range(k)]
            assert all(len({phi[w] for w in N[v]})>=min(3,len(N[v])) for v in range(k))
            print("FINAL coloring",phi)
        else:
            print("DRUP lines",sol.get_proof())

types = list(product(K,repeat=2))
forbidden = list(product((3,2,1),repeat=2))
rects = [sum(1<<j for j,(a,b) in enumerate(types) if a!=i and b!=h)
         for i,h in forbidden]
stats,marginhist,sizehist = Counter(),Counter(),Counter()
best = None
bestkey = (100,100,100)
cuts = list(tripods())
assert sum(z[3] for z in cuts)==1156
print("reflection representatives",len(cuts),flush=True)

for ic,(center,arms,Q,weight) in enumerate(cuts):
    if monotonic()-start>257:
        print("TIME PREFIX",ic,"of",len(cuts),flush=True)
        break
    boundary = outer(Q)
    rem = set(range(len(F)))-Q
    N = [0]*n
    pool = []
    for (u,v),(i,j) in inc.items():
        if i not in rem and j not in rem:
            continue
        N[u] |= 1<<v
        N[v] |= 1<<u
        if {i,j}<=rem:
            sides = {k for k,arm in enumerate(arms) if (D[i]|D[j]).intersection(arm)}
            if sides:
                y, = set(F[i])-{u,v}
                z, = set(F[j])-{u,v}
                pool.append(((u,y,v,z),{i,j},sides))
    assert n-sum(s.bit_count() for s in N)//2+len(rem)==1
    stats["cuts"] += weight
    for (h,p,si),(g,q,sj) in combinations(pool,2):
        if p&q or len(si|sj)<2:
            continue
        R = bitset(h+g)
        reach = []
        for hole in (h,g):
            ns = 0
            for v in hole:
                ns |= N[v]
            reach.append(ns & ~R)
        def qualifies(U):
            return any(C.bit_count()>=8 and C&reach[0] and C&reach[1]
                       for C in components(U,N))
        if not qualifies(V^R):
            continue
        stats["eligible unmarked hole pairs"] += weight
        faces = [F[i] for i in sorted(rem-p-q)]
        # Cover DP counts *every* mark subset; not just maximal ones.
        usable = [(f,bitset(f)) for f in faces if (R|bitset(f)).bit_count()<=n-8]
        covers = {R:1}
        for f,b in usable:
            nxt = covers.copy()
            for W,mult in covers.items():
                T = W|b
                if T.bit_count()<=n-8:
                    nxt[T] = nxt.get(T,0)+mult
            covers = nxt
        covers = [(V^W,mult) for W,mult in covers.items() if qualifies(V^W)]
        base = onehot(n)
        base += [[x(h[0],0)],[x(h[1],1)]]
        for hole in (h,g):
            for i,v in enumerate(hole):
                base += [[-x(v,c),-x(hole[i-1],c)] for c in K]
        nxtvar = 4*n
        eq = []
        for hole in (h,g):
            for i in (0,1):
                a,b = hole[i],hole[i+2]
                nxtvar += 1
                eq.append(nxtvar)
                for c in K:
                    base += [[-nxtvar,-x(a,c),x(b,c)],[-x(a,c),-x(b,c),nxtvar]]
        star = {}
        for v in members(V^R):
            nxtvar += 1
            star[v] = nxtvar
            # The removed diagonals have only rim endpoints.
            base.extend([-nxtvar]+cl for cl in stars(members(N[v])))
        mark = []
        for f,b in usable:
            nxtvar += 1
            mark.append(nxtvar)
            base.extend([-nxtvar,-x(v,c),-x(w,c)] for v,w in pairs(f) for c in K)
        typepins = [[z if not(j&b) else -z for z,(j,b) in
                     zip(eq,((a,2),(a,1),(u,2),(u,1)))] for a,u in types]
        with Minisat22(bootstrap_with=base) as sol:
            for U,mult in covers:
                I = [i for i,(f,b) in enumerate(usable) if not b&U]
                pins = [star[v] for v in members(U)]+[mark[i] for i in I]
                support = 0
                for j,pin in enumerate(typepins):
                    if sol.solve(assumptions=pins+pin):
                        support |= 1<<j
                hits = [(support&r).bit_count() for r in rects]
                m = min(hits)
                size = support.bit_count()
                actual = [ab for j,ab in enumerate(types) if support>>j&1]
                correlated = size<len({a for a,b in actual})*len({b for a,b in actual})
                stats["saturated frames"] += weight
                stats["actual marked frames covered"] += weight*mult
                stats["correlated saturated frames"] += weight*correlated
                marginhist[m] += weight
                sizehist[size] += weight
                key = (m,not correlated,size)
                if key<bestkey:
                    bestkey = key
                    best = dict(n=n,center=F[center],arms=[[F[i] for i in arm] for arm in arms],
                                outer=boundary,holes=(h,g),marked=[usable[i][0] for i in I],
                                U=list(members(U)),support=["ABCD"[a]+"ABCD"[b] for a,b in actual],
                                rectangle_hits=hits)
                if not m:
                    print("MISS",best,flush=True)
                    independent_check(boundary,(h,g),faces,{usable[i][0] for i in I},
                                      forbidden[hits.index(0)])
                    raise SystemExit
else:
    print("COMPLETE")
print("counts (reflections restored)",dict(stats),"margin histogram",sorted(marginhist.items()),
      "support sizes",sorted(sizehist.items()),"seconds",round(monotonic()-start,1))
print("tightest, preferring correlation",best)
```
