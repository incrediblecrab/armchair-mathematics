```python
from itertools import product
from time import monotonic
from collections import Counter, deque
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver, NoSuchSolverError

def run(m, seconds):
    start = monotonic()
    n, t = 4*m+2, (2*(4*m+2)+4)//5
    def edge(u,v):
        return tuple(sorted((u,v)))
    def bag(i):
        j = i%m
        return (j, m+j, 2*m+j)
    E = []
    for i in range(m):
        r,u,d = bag(i)
        R,U,D = bag(i+1)
        h = 3*m+i
        E.extend(edge(a,b) for a,b in (
            (r,u),(r,d),(u,4*m),(d,4*m+1),(u,U),(d,D),
            (h,r),(h,u),(h,d),(h,R),(h,U),(h,D)))
    q = len(E)
    eid = {e:i+1 for i,e in enumerate(E)}
    assert len(eid)==q==12*m
    def ev(a,b):
        return eid[edge(a,b)]
    N = [[] for _ in range(n)]
    for i,(u,v) in enumerate(E,1):
        N[u].append((v,i))
        N[v].append((u,i))
    F = {3:[],5:[],7:[]}
    def dfs(s,u,used,P,limit):
        for v,h in N[u]:
            if v==s and len(P)+1 in F and P[0]<h:
                F[len(P)+1].append(tuple(P+[h]))
            elif v>s and not (used>>v&1) and len(P)<limit-1:
                dfs(s,v,used|1<<v,P+[h],limit)
    for s in range(n):
        dfs(s,s,1<<s,[],7 if m==6 else 5)
    assert (len(F[3]),len(F[5]))==(8*m,28*m)
    try:
        sat = Solver(name='cadical195')
    except NoSuchSolverError:
        sat = Solver(name='g4')
    top = q
    def new():
        nonlocal top
        top += 1
        return top
    def clause(L):
        sat.add_clause(L)
    for C in F[3]+F[5]:
        clause([-h for h in C])
    emin = 7*(n-2*(t-1))
    enc = CardEnc.atleast(list(range(1,q+1)),emin,top_id=top,
                          encoding=EncType.totalizer)
    top = enc.nv
    for C in enc.clauses:
        clause(C)

    if m==6:
        # The four-odd-face argument in the question forces exactly 42 edges.
        # With unit costs, min edge transversal >= 6 = 42/7. Thus x=1/7
        # is optimal. Every retained edge must be on a 7-cycle: otherwise
        # reducing just its coordinate slightly preserves every odd-cycle inequality.
        enc = CardEnc.atmost(list(range(1,q+1)),42,top_id=top,
                             encoding=EncType.totalizer)
        top = enc.nv
        for C in enc.clauses:
            clause(C)
        support = [[] for _ in E]
        for C in F[7]:
            y = new()
            for h in C:
                clause([-y,h])
                support[h-1].append(y)
        for h,ys in enumerate(support,1):
            clause([-h]+ys)

    # Lex leaders order assignments but do not require any graph symmetry.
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
            if x==y:
                continue
            pre = [] if prefix is None else [-prefix]
            clause(pre+[x,-y])
            z = new()
            clause(pre+[x,y,z])
            clause(pre+[-x,-y,z])
            prefix = z

    # A circumference sector has boundary triples (rim, upper spoke midpoint,
    # lower spoke midpoint) and one interior vertex, the rim-edge midpoint.
    # An interval table entry certifies an independent set with fixed boundary
    # masks and >= j interior vertices, ignoring edges within the end triples.
    # The two complementary intervals meet only in their end triples.
    T = new()
    clause([T])
    gates = {():T}
    def no_edges(es):
        key = tuple(sorted(set(es)))
        if len(key)==1:
            return -key[0]
        if key not in gates:
            y = new()
            gates[key] = y
            clause(list(key)+[y])
        return gates[key]
    def available(i,b,poles):
        r,u,d = bag(i)
        es = []
        if b&1 and b&2: es.append(ev(r,u))
        if b&1 and b&4: es.append(ev(r,d))
        if b&2 and poles&1: es.append(ev(u,4*m))
        if b&4 and poles&2: es.append(ev(d,4*m+1))
        return no_edges(es)
    wt = [x.bit_count() for x in range(8)]
    base = {}
    for i in range(m):
        X,Y = bag(i),bag(i+1)
        h = 3*m+i
        D = {}
        for a,b in product(range(8),repeat=2):
            es = [ev(X[k],Y[k]) for k in (1,2) if a&b&(1<<k)]
            mid = [ev(h,Z[k]) for Z,c in ((X,a),(Y,b)) for k in range(3)
                   if c&(1<<k)]
            D[a,b] = [no_edges(es),no_edges(es+mid)]
        base[i] = D

    def add_mode(poles):
        limit = t-poles.bit_count()
        def interval(i,L):
            if L==1:
                return base[i%m]
            h = L//2
            j = (i+h)%m
            left,right = interval(i,h),interval(j,L-h)
            out = {}
            for a,b in product(range(8),repeat=2):
                size = min(limit,4*L-3)
                # implication lists indexed by achieved cardinality
                rules = [set() for _ in range(size+1)]
                for c in range(8):
                    av = available(j,c,poles)
                    for x,lx in enumerate(left[a,c]):
                        for y,ry in enumerate(right[c,b]):
                            z = min(size,x+y+wt[c])
                            body = tuple(sorted({av,lx,ry}-{T}))
                            rules[z].add(body)
                guaranteed = max((z for z in range(size+1) if () in rules[z]),
                                 default=0)
                V = [T]*(guaranteed+1)+[new() for _ in range(size-guaranteed)]
                for z in range(guaranteed+1,size+1):
                    if z>guaranteed+1:
                        clause([-V[z],V[z-1]])
                    for body in rules[z]:
                        clause([-u for u in body]+[V[z]])
                out[a,b] = V
            return out
        h = m//2
        L,R = interval(0,h),interval(h,m-h)
        for a,b in product(range(8),repeat=2):
            av = {available(0,a,poles),available(h,b,poles)}-{T}
            for x,lx in enumerate(L[a,b]):
                y = max(0,limit-wt[a]-wt[b]-x)
                if y<len(R[b,a]):
                    clause([-u for u in ((av|{lx,R[b,a][y]})-{T})])
        print("encoded",m,"pole mask",poles,"variables",top,
              "time",round(monotonic()-start,2),flush=True)

    def odd_girth(kept):
        G = [[] for _ in range(n)]
        for u,v in kept:
            G[u].append(v)
            G[v].append(u)
        g = float('inf')
        for s in range(n):
            dist = {2*s:0}
            Q = deque([2*s])
            while Q:
                x = Q.popleft()
                if x==2*s+1:
                    g = min(g,dist[x])
                    break
                for v in G[x//2]:
                    y = 2*v+1-(x&1)
                    if y not in dist:
                        dist[y] = 1+dist[x]
                        Q.append(y)
        return g

    modes = {0}
    add_mode(0)
    while monotonic()-start < seconds:
        sat.conf_budget(3000)
        res = sat.solve_limited()
        if res is None:
            continue
        if not res:
            print("UNRESTRICTED UNSAT",m,"all alpha >=",t,
                  "pole masks needed",sorted(modes),
                  "seconds",round(monotonic()-start,2),flush=True)
            break
        kept = [E[v-1] for v in sat.get_model() if 1<=v<=q]
        C = CardEnc.atleast(list(range(1,n+1)),t,top_id=n)
        with Solver(name='m22', bootstrap_with=C.clauses+
                    [[-u-1,-v-1] for u,v in kept]) as vsat:
            if not vsat.solve():
                g = odd_girth(kept)
                assert g>=7 and 2*n>5*(t-1)
                print("HIT",m,"n",n,"alpha <=",t-1,"odd girth",g,
                      "edges",kept,flush=True)
                break
            vset = {v-1 for v in vsat.get_model() if 1<=v<=n}
        p = int(4*m in vset)+2*int(4*m+1 in vset)
        assert p not in modes, (p,vset)
        modes.add(p)
        add_mode(p)
    else:
        print("UNRESTRICTED INCOMPLETE",m,"pole masks",sorted(modes),
              "solver stats",sat.accum_stats(),flush=True)
    sat.delete()

run(6,70)
run(9,203)
```
