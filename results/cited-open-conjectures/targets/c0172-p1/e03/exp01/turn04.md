```python
from collections import Counter, defaultdict
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Minisat22, Glucose3

# Include repeated arm lengths. Certify subcubes of face masks using explicit
# frame colorings, checking each witness against the actual frame adjacency.
K = range(4)
excluded = list(product((3,2,1), repeat=2))
rectbits = {(a,b): sum(1<<j for j,(i,k) in enumerate(excluded) if a!=i and b!=k)
            for a,b in product(K,repeat=2)}
start = monotonic()

def bit(vs):
    return sum(1<<v for v in set(vs))

def mem(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def var(v,c):
    return 1+4*v+c

def onehot(n):
    return ([[var(v,c) for c in K] for v in range(n)] +
            [[-var(v,a),-var(v,b)] for v in range(n) for a,b in combinations(K,2)])

def starclauses(N):
    t = min(len(N),3)
    if t:
        for S in combinations(K,t-1):
            yield [var(v,c) for v in N for c in K if c not in S]

def edge(a,b):
    return (min(a,b),max(a,b))

def perimeter(f):
    return [edge(v,f[i-1]) for i,v in enumerate(f)]

def geometry(n):
    F = sorted([(0,1,2),(n-3,n-2,n-1)] +
               [(i,i+d,i+3) for i in range(n-3) for d in (1,2)])
    inc = defaultdict(list)
    for i,f in enumerate(F):
        for e in perimeter(f):
            inc[e].append(i)
    D = [set() for f in F]
    for i,j in inc.values():
        D[i].add(j)
        D[j].add(i)
    B = list(map(bit,F))
    tips = 1 | (1<<(n-1))
    for c,f in enumerate(F):
        reflect = tuple(n-1-v for v in reversed(f))
        assert reflect!=f
        if reflect<f:
            continue
        arms = [(i,) for i in sorted(D[c])]
        Q = {c,*D[c]}
        W = bit(v for i in Q for v in F[i])
        if W.bit_count()!=6 or any(len(Q&D[i])!=1 for i in D[c]):
            continue
        def extend(k,Q,W):
            if k==3:
                yield tuple(arms),Q,W
                return
            yield from extend(k+1,Q,W)
            old = arms[k]
            if len(old)<4:
                for j in sorted(D[old[-1]]-Q):
                    if D[j]&Q=={old[-1]} and (B[j]&~W).bit_count()==1:
                        arms[k] = old+(j,)
                        yield from extend(k,Q|{j},W|B[j])
                        arms[k] = old
        for ar,Q,W in extend(0,Q,W):
            side = defaultdict(int)
            for k,arm in enumerate(ar):
                for i in arm:
                    for j in D[i]-Q:
                        side[j] |= 1<<k
            near = set(side)
            patchable = W
            for i in near:
                patchable |= B[i]
                for j in D[i]-Q:
                    patchable |= B[j]
            if tips & ~patchable:
                continue
            pool = []
            L = defaultdict(list)
            for (a,b), (i,j) in inc.items():
                if (i in Q)!=(j in Q):
                    L[a].append(b)
                    L[b].append(a)
                if i in Q or j in Q or not (i in near or j in near):
                    continue
                x, = set(F[i])-{a,b}
                y, = set(F[j])-{a,b}
                pool.append(((a,x,b,y),{i,j},side[i]|side[j],B[i]|B[j]))
            assert all(len(q)==2 for q in L.values())
            outer = [min(L)]
            outer.append(min(L[outer[0]]))
            while True:
                a,b = outer[-2:]
                z, = set(L[b])-{a}
                if z==outer[0]:
                    break
                assert z not in outer
                outer.append(z)
            assert len(outer)==len(L)==len(Q)+2
            outer = tuple(outer)
            for (h,p,si,b),(g,q,sj,d) in combinations(pool,2):
                if tips & ~(W|b|d) or p&q or (si|sj).bit_count()<2:
                    continue
                faces = tuple(F[i] for i in range(len(F)) if i not in Q|p|q)
                boundary_faces = [outer,h,g,*faces]
                counts = Counter(e for walk in boundary_faces for e in perimeter(walk))
                assert all(len(w)==len(set(w)) for w in boundary_faces)
                assert all(k==2 for k in counts.values()) and n-len(counts)+len(boundary_faces)==2
                N = [set() for _ in range(n)]
                for u,v in counts:
                    N[u].add(v)
                    N[v].add(u)
                yield (h,g),faces,N,(f,tuple(tuple(F[i] for i in a) for a in ar),outer)

def verify_filled(n,holes,faces,desc,marked,ej):
    k = n
    walks = [desc[2]]
    def add(f,guard):
        nonlocal k
        if not guard:
            walks.append(f)
            return
        walks.extend((f[i-1],v,k) for i,v in enumerate(f))
        k += 1
    for i,f in enumerate(faces):
        add(f,bool((marked>>i)&1))
    for h,e in zip(holes,excluded[ej]):
        a,x,b,y = h[1:]+h[:1] if e==1 else h
        m = 2 if e==3 else 3
        P = [x,*range(k,k+m-1),y]
        k += m-1
        for u,v in zip(P,P[1:]):
            add((a,u,v),True)
            add((b,u,v),True)
    N = [set() for _ in range(k)]
    L = [defaultdict(list) for _ in range(k)]
    E = Counter()
    for f in walks:
        assert len(f)==len(set(f))
        for i,v in enumerate(f):
            a,b = f[i-1],f[(i+1)%len(f)]
            E[edge(v,b)] += 1
            N[v].update((a,b))
            L[v][a].append(b)
            L[v][b].append(a)
    def connected(A,s):
        seen,todo = set(),[s]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(A[u])
        return seen
    assert all(x==2 for x in E.values()) and k-len(E)+len(walks)==2
    assert len(connected(N,0))==k
    assert all(len(f)==3 for f in walks[1:])
    for v in range(k):
        assert all(len(q)==2 for q in L[v].values())
        assert connected(L[v],next(iter(N[v])))==N[v]
    clauses = onehot(k)
    for ns in N:
        clauses.extend(starclauses(ns))
    with Glucose3(bootstrap_with=clauses,with_proof=True) as sol:
        ok = sol.solve()
        print("final unrestricted SAT",ok,"order",k,"size",len(E),"walks",walks,flush=True)
        if ok:
            model = sol.get_model()
            phi = [next(c for c in K if model[var(v,c)-1]>0) for v in range(k)]
            assert all(len({phi[w] for w in ns})>=min(3,len(ns)) for ns in N)
            print("actual coloring",phi)
        else:
            print("DRUP",sol.get_proof())

def certify(n,holes,faces,N,st):
    R = bit(v for h in holes for v in h)
    nonrim = ((1<<n)-1)^R
    C = onehot(n)
    last = 4*n
    for h in holes:
        for a,b in perimeter(h):
            C.extend([-var(a,c),-var(b,c)] for c in K)
    C += [[var(holes[0][0],0)],[var(holes[0][1],1)]]
    avoid = []
    for h in holes:
        eq = []
        for i in (0,1):
            a,b = h[i],h[i+2]
            last += 1
            eq.append(last)
            for c in K:
                C.extend([[-last,-var(a,c),var(b,c)],[-var(a,c),-var(b,c),last]])
        z = {}
        for j in (1,2,3):
            last += 1
            z[j] = last
            C.append([-last,eq[0] if j&2 else -eq[0],eq[1] if j&1 else -eq[1]])
        avoid.append(z)
    request = [[avoid[0][a],avoid[1][b]] for a,b in excluded]
    star = {}
    for v in mem(nonrim):
        last += 1
        star[v] = last
        C.extend([-last]+cl for cl in starclauses(N[v]))
    mark = []
    for f in faces:
        last += 1
        mark.append(last)
        C.extend([-last,-var(a,c),-var(b,c)] for a,b in perimeter(f) for c in K)
    fm = list(map(bit,faces))
    full = (1<<len(faces))-1
    maxdepth = 0
    with Minisat22(bootstrap_with=C) as sol:
        def visit(yes,no,covered,need):
            nonlocal maxdepth
            st["nodes"] += 1
            maxdepth = max(maxdepth,(yes|no).bit_count())
            maybe = full^no
            required_stars = nonrim & ~covered
            pins = [mark[i] for i in mem(maybe)]+[star[v] for v in mem(required_stars)]
            while need:
                j = (need&-need).bit_length()-1
                st["solves"] += 1
                if sol.solve(assumptions=pins+request[j]):
                    model = sol.get_model()
                    phi = [next(c for c in K if model[var(v,c)-1]>0) for v in range(n)]
                    assert all(len({phi[v] for v in faces[i]})==3 for i in mem(maybe))
                    assert all(len({phi[w] for w in N[v]})>=min(3,len(N[v]))
                               for v in mem(required_stars))
                    jt = []
                    for h in holes:
                        a,b,c,d = (phi[v] for v in h)
                        assert a!=b and b!=c and c!=d and d!=a
                        jt.append(2*(a!=c)+(b!=d))
                    got = rectbits[tuple(jt)]
                    assert got & (1<<j)
                    need &= ~got
                    st["checked witness maps"] += 1
                    continue
                possible_decisions = maybe^yes
                if not possible_decisions:
                    return yes,j
                core = set(sol.get_core())
                cs = bit(v for v in mem(required_stars) if star[v] in core)
                i = max(mem(possible_decisions), key=lambda i:(
                        int(mark[i] in core)+bool(cs&fm[i]),(cs&fm[i]).bit_count(),
                        (fm[i]&required_stars).bit_count(),-i))
                b = 1<<i
                fail = visit(yes|b,no,covered|fm[i],need)
                if fail is not None:
                    return fail
                return visit(yes,no|b,covered,need)
            return None
        fail = visit(0,0,0,511)
    return fail,maxdepth

stats = Counter()
distinct = Counter()
widths = {}
depthhist = Counter()
hard = None
harddepth = -1
for n in range(6,29):
    s = Counter()
    done = True
    for holes,faces,N,desc in geometry(n):
        if monotonic()-start>260:
            done = False
            break
        fail,depth = certify(n,holes,faces,N,s)
        s["geometries"] += 2
        s["mask choices"] += 2<<len(faces)
        depthhist[depth] += 2
        if len(set(map(len,desc[1])))==3:
            distinct["geometries"] += 2
            distinct["mask choices"] += 2<<len(faces)
        if depth>harddepth:
            harddepth = depth
            hard = dict(n=n,center=desc[0],arms=desc[1],outer=desc[2],holes=holes,
                        depth=depth)
        if fail is not None:
            mask,j = fail
            print("MISS",desc,holes,faces,[faces[i] for i in mem(mask)],excluded[j],flush=True)
            verify_filled(n,holes,faces,desc,mask,j)
            raise SystemExit
    stats.update(s)
    widths[n] = s["geometries"]
    print("width",n,"complete",done,"geometries",s["geometries"],
          "elapsed",round(monotonic()-start,1),flush=True)
    if not done:
        break
print("totals",dict(stats),"distinct-length stratum",dict(distinct),
      "widths",widths,"split depth histogram",sorted(depthhist.items()),"deepest example",hard)
```
