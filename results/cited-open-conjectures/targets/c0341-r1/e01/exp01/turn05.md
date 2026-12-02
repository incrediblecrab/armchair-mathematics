```python
from collections import Counter, deque
from itertools import product
from time import monotonic
from pysat.card import CardEnc
from pysat.solvers import Solver, NoSuchSolverError

def optimize(m, incumbent_mask, r, deadline):
    # Decide whether any unrestricted spanning subgraph beats the known alpha=r.
    # No edge-count bound, planar theorem, or rotation invariance is assumed.
    n = 4*m + 2
    def edge(a,b):
        return (a,b) if a<b else (b,a)
    def bag(i):
        return tuple(j*m+i%m for j in range(3))
    E = []
    for i in range(m):
        a,b,c = bag(i)
        A,B,C = bag(i+1)
        h = 3*m+i
        E.extend(edge(x,y) for x,y in (
            (a,b),(a,c),(b,4*m),(c,4*m+1),(b,B),(c,C),
            (h,a),(h,b),(h,c),(h,A),(h,B),(h,C)))
    q = len(E)
    idx = {e:i for i,e in enumerate(E,1)}
    assert len(idx)==q==12*m
    def ev(u,v):
        return idx[edge(u,v)]

    def iset(edges,k):
        enc = CardEnc.atleast(lits=list(range(1,n+1)),bound=k,top_id=n)
        with Solver(name='m22', bootstrap_with=enc.clauses+
                    [[-u-1,-v-1] for u,v in edges]) as s:
            if s.solve():
                return {v-1 for v in s.get_model() if 1<=v<=n}
            return None

    def odd_girth(edges):
        adj = [[] for _ in range(n)]
        for u,v in edges:
            adj[u].append(v)
            adj[v].append(u)
        g = float('inf')
        for s in range(n):
            dist = {2*s:0}
            Q = deque([2*s])
            while Q:
                x = Q.popleft()
                if x==2*s+1:
                    g = min(g,dist[x])
                    break
                for v in adj[x//2]:
                    y = 2*v+1-(x&1)
                    if y not in dist:
                        dist[y] = dist[x]+1
                        Q.append(y)
        return g

    incumbent = [e for i,e in enumerate(sorted(E)) if incumbent_mask>>i&1]
    I = iset(incumbent,r)
    g = odd_girth(incumbent)
    assert I is not None and iset(incumbent,r+1) is None and g>=7
    print("VERIFIED UPPER WITNESS",m,"alpha",r,"odd girth",g,
          "edges",len(incumbent),"mask",hex(incumbent_mask),"IS",sorted(I),flush=True)

    N = [[] for _ in range(n)]
    for j,(u,v) in enumerate(E,1):
        N[u].append((v,j))
        N[v].append((u,j))
    cycles = []
    def walk(s,u,V,P):
        for v,j in N[u]:
            if v==s and len(P) in (2,4) and P[0]<j:
                cycles.append(tuple(P+[j]))
            elif v>s and v not in V and len(P)<4:
                walk(s,v,V|{v},P+[j])
    for s in range(n):
        walk(s,s,{s},[])
    assert Counter(map(len,cycles))=={3:8*m,5:28*m}

    try:
        sat = Solver(name='cadical195')
    except NoSuchSolverError:
        sat = Solver(name='g4')
    put = sat.add_clause
    top = q
    def new():
        nonlocal top
        top += 1
        return top

    # An optimum can be extended to an inclusion-maximal admissible graph.
    # Every missing edge in that extension completes a triangle or pentagon.
    blockers = [[] for _ in E]
    for C in cycles:
        put([-j for j in C])
        for j in C:
            y = new()
            blockers[j-1].append(y)
            for k in C:
                if k!=j:
                    put([-y,k])
    for j,ys in enumerate(blockers,1):
        put([j]+ys)

    # Keep a lexicographically greatest representative under host automorphisms.
    def act(v,a,s,f):
        if v>=4*m:
            return 4*m+((v-4*m)^f)
        p,i = divmod(v,m)
        j = (s*i+a-int(p==3 and s==-1))%m
        return (3-p if f and p in (1,2) else p)*m+j
    for a,s,f in product(range(m),(1,-1),(0,1)):
        prefix = None
        for x,(u,v) in enumerate(E,1):
            y = ev(act(u,a,s,f),act(v,a,s,f))
            if x!=y:
                pre = [] if prefix is None else [-prefix]
                put(pre+[x,-y])
                z = new()
                put(pre+[x,y,z])
                put(pre+[-x,-y,z])
                prefix = z

    T = new()
    put([T])
    gates = {():T}
    def absent(es):
        key = tuple(sorted(set(es)))
        if len(key)==1:
            return -key[0]
        if key not in gates:
            gates[key] = new()
            put(list(key)+[gates[key]])
        return gates[key]

    def bag_ok(i,a,p):
        u,v,w = bag(i)
        es = []
        if a&1 and a&2: es.append(ev(u,v))
        if a&1 and a&4: es.append(ev(u,w))
        if a&2 and p&1: es.append(ev(v,4*m))
        if a&4 and p&2: es.append(ev(w,4*m+1))
        return absent(es)

    masks = range(8)
    base = []
    for i in range(m):
        X,Y,h = bag(i),bag(i+1),3*m+i
        D = {}
        for a,b in product(masks,repeat=2):
            es = [ev(X[k],Y[k]) for k in (1,2) if a&b&(1<<k)]
            mid = [ev(h,Z[k]) for Z,c in ((X,a),(Y,b)) for k in range(3)
                   if c&(1<<k)]
            D[a,b] = [absent(es),absent(es+mid)]
        base.append(D)

    loaded = set()
    def load(p):
        # Entry j means that >=j interior vertices can be selected with the
        # two indicated boundary masks. Boundary-bag edges are checked at joins.
        cap = r-p.bit_count()
        def interval(i,L):
            if L==1:
                return base[i%m]
            h = L//2
            j = (i+h)%m
            left,right = interval(i,h),interval(j,L-h)
            out = {}
            size = min(cap,4*L-3)
            for a,b in product(masks,repeat=2):
                rules = [set() for _ in range(size+1)]
                for c in masks:
                    av = bag_ok(j,c,p)
                    for x,lx in enumerate(left[a,c]):
                        for y,ry in enumerate(right[c,b]):
                            z = min(size,x+y+c.bit_count())
                            rules[z].add(tuple(sorted({av,lx,ry}-{T})))
                certain = max(z for z in range(size+1) if () in rules[z])
                V = [T]*(certain+1)+[new() for _ in range(size-certain)]
                for z in range(certain+1,size+1):
                    if z>certain+1:
                        put([-V[z],V[z-1]])
                    for body in rules[z]:
                        put([-u for u in body]+[V[z]])
                out[a,b] = V
            return out
        h = m//2
        L,R = interval(0,h),interval(h,m-h)
        for a,b in product(masks,repeat=2):
            av = {bag_ok(0,a,p),bag_ok(h,b,p)}
            for x,lx in enumerate(L[a,b]):
                y = max(0,cap-a.bit_count()-b.bit_count()-x)
                if y<len(R[b,a]):
                    put([-u for u in ((av|{lx,R[b,a][y]})-{T})])
        loaded.add(p)
        print("MODE",m,p,"threshold",r,"vars",top,flush=True)

    load(0)
    last = monotonic()
    while monotonic()<deadline:
        sat.conf_budget(1500)
        res = sat.solve_limited()
        if res is None:
            if len(loaded)<4 and monotonic()-last>15:
                load(next(p for p in (3,1,2) if p not in loaded))
                last = monotonic()
            continue
        if not res:
            print("SHARP UNRESTRICTED MINIMUM",m,r,"UNSAT for alpha <=",r-1,
                  "modes",sorted(loaded),flush=True)
            break
        kept = [E[v-1] for v in sat.get_model() if 1<=v<=q]
        I = iset(kept,r)
        if I is None:
            k = r-1
            while (I:=iset(kept,k)) is None:
                k -= 1
            g = odd_girth(kept)
            assert g>=7
            z = sum(1<<j for j,e in enumerate(sorted(E)) if e in set(kept))
            print("IMPROVED UNRESTRICTED",m,"alpha",k,"odd girth",g,
                  "edges",len(kept),"mask",hex(z),"IS",sorted(I),
                  "2n-5alpha",2*n-5*k,flush=True)
            break
        p = int(4*m in I)+2*int(4*m+1 in I)
        assert p not in loaded
        load(p)
        last = monotonic()
    else:
        print("SHARPNESS UNRESOLVED",m,"certified interval",
              ((2*n+4)//5,r),"modes",sorted(loaded),flush=True)
    sat.delete()

start = monotonic()
optimize(6,0x734437734726cfbbfb,12,start+65)
optimize(9,0x743272e53bdc6d236933ab3e9b6,17,start+278)
```
