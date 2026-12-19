```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

# Recheck the order-8 result before extending it: absorbing an exit into
# a local separator is NOT valid if that exit is the deleted arc's tail.
# Retain every saturated fan cut with 0, 1, or 2 local blockers.
def build(n, overlap, strengthen):
    V = range(n)
    I = set(range(3))
    O = set(range(overlap)) | set(range(3, 6-overlap))
    F = []
    top = 0

    def new():
        nonlocal top
        top += 1
        return top

    def AND(xs):
        a = new()
        F.extend([[-a,x] for x in xs])
        F.append([a]+[-x for x in xs])
        return a

    def rhs(xs, count):
        nonlocal top
        with ITotalizer(lits=xs, ubound=count-1, top_id=top) as z:
            F.extend(z.cnf.clauses)
            top = z.top_id
            return list(z.rhs)

    def amo(xs):
        F.extend([-a,-b] for a,b in combinations(xs,2))

    def atleast(xs,d,g=[]):
        F.extend(g+list(j) for j in combinations(xs,len(xs)-d+1))

    E = {(u,v):new() for u in V for v in V if u!=v}
    r = [new() for u in V]
    c = [new() for u in V]
    for u in V:
        F.append([r[u],c[u]])
        for X,port,hi in (([E[u,v] for v in V if v!=u],u in O,r[u]),
                          ([E[v,u] for v in V if v!=u],u in I,c[u])):
            d = 3-int(port)
            atleast(X,d)
            atleast(X,d+1,[-hi])
            F.extend([hi]+[-x for x in j] for j in combinations(X,d+1))

    H = {(u,v):AND([a,r[u],c[v]]) for (u,v),a in E.items()}
    fwd = {e:new() for e in E}
    rev = {e:new() for e in E}
    fw = {e:[] for e in E}
    bw = {e:[] for e in E}
    if strengthen:
        # Two heavy arcs with the same tail cannot both have exit witnesses:
        # both complementary negative fragments would contain almost all of
        # the other chambers, violating Lemma 2.1. Reverse for entry witnesses.
        for u in V:
            amo([fwd[u,v] for v in V if v!=u])
            amo([rev[v,u] for v in V if v!=u])
        # Every matching can be used. Matching a heavy exit to a heavy entry
        # consumes the exit's forward slot and the entry's reverse slot:
        # delete the two other exit tails, or the two other entry heads.
        for u in O:
            for v in I:
                F.extend([-c[v],-fwd[u,w]] for w in V if w!=u)
                F.extend([-r[u],-rev[w,v]] for w in V if w!=v)

        P = [AND([r[u],c[u]]) for u in V]
        Q = [AND([a,-r[u],-c[v]]) for (u,v),a in E.items()]
        pm = (n-2)//5
        ph = rhs(P,pm+1)
        F.append([-ph[pm]])
        xo = rhs([-r[u] for u in sorted(O)],3)
        yi = rhs([-c[u] for u in sorted(I)],3)
        for low in ([-x for x in r],[-x for x in c]):
            z = rhs(Q+low,n)
            for p in range(pm+1):
                g = [] if p==0 else [-ph[p-1]]
                # h-q >= max(r,c)+3p and h <= r+c-1 per chamber.
                for j in range(4):
                    gg = g+([-xo[j-1],-yi[j-1]] if j else [])
                    F.append(gg+[-z[n-1-3*p-j]])
                # If both heavy port types exist, distinct witness slots
                # give h_internal <= r+c-#heavy_exits-#heavy_entries.
                # Substitution gives q_internal+3p+3 <= min(r,c).
                for u in O:
                    for v in I:
                        F.append(g+[-r[u],-c[v],-z[n-3*p-3]])
        for u,w in combinations(V,2):
            for v,x in combinations([a for a in V if a!=u and a!=w],2):
                F.append([-H[u,v],-H[u,x],-H[w,v],-H[w,x]])

    counts = [0]*3
    for s in range(3):
        for S in combinations(V,s):
            live = [u for u in V if u not in S]
            for m in range(1,(1<<len(live))-1):
                L = [u for i,u in enumerate(live) if (m>>i)&1]
                R = [u for i,u in enumerate(live) if not (m>>i)&1]
                ex = s+sum(u in O for u in L)==2
                en = s+sum(v in I for v in R)==2
                if not (ex or en):
                    continue
                C = [(u,v) for u in L for v in R]
                F.append([E[e] for e in C])
                # Without the unique crossing, these are upper bounds for
                # all the outdegrees on L and all the indegrees on R.
                ol = {u:len(L)-1+s+int(u in O) for u in L}
                ir = {v:len(R)-1+s+int(v in I) for v in R}
                if min(min(ol.values()),min(ir.values()))<3:
                    continue
                counts[s] += 1
                a = new()
                tail = {u:new() for u in L}
                head = {v:new() for v in R}
                amo(tail.values())
                amo(head.values())
                for u in L:
                    if ol[u]==3:
                        F.append([-a,-r[u],tail[u]])
                for v in R:
                    if ir[v]==3:
                        F.append([-a,-c[v],head[v]])
                for u,v in C:
                    F.extend([[-a,-E[u,v],tail[u]],[-a,-E[u,v],head[v]]])
                    if ex:
                        fw[u,v].append(a)
                    if en:
                        bw[u,v].append(a)
    for e in E:
        F.extend([[-H[e],fwd[e],rev[e]],[-fwd[e],H[e]],[-rev[e],H[e]],
                  [-fwd[e]]+fw[e],[-rev[e]]+bw[e]])

    def lex(X,Y):
        pairs = [(x,y) for x,y in zip(X,Y) if x!=y]
        prefix=[]
        for i,(x,y) in enumerate(pairs):
            F.append(prefix+[-x,y])
            if i+1<len(pairs):
                a=new()
                F.extend([prefix+[x,y,a],prefix+[-x,-y,a]])
                prefix=[-a]
    vec = r+c+list(E.values())
    def perm(p,reverse):
        lex(vec,([c[p[u]] for u in V]+[r[p[u]] for u in V] if reverse
                 else [r[p[u]] for u in V]+[c[p[u]] for u in V])+
            [E[p[v],p[u]] if reverse else E[p[u],p[v]] for u,v in E])
    for u,v in combinations(V,2):
        if (u in I,u in O)==(v in I,v in O):
            p=list(V)
            p[u],p[v]=v,u
            perm(p,False)
    p=list(V)
    for u,v in zip(sorted(I-O),sorted(O-I)):
        p[u],p[v]=v,u
    perm(p,True)
    return F,E,I,O,counts

def direct(n,I,O,arcs):
    for m in (2,3):
        N=n*m
        V=set(range(N))
        A=[set() for _ in V]
        for j in range(m):
            for u,v in arcs:
                A[j*n+u].add(j*n+v)
            for u,v in zip(sorted(O),sorted(I)):
                A[j*n+u].add(((j+1)%m)*n+v)
        B=[set() for _ in V]
        for u in V:
            for v in A[u]:
                B[v].add(u)
        tests=[set(S) for s in range(3) for S in combinations(range(N),s)]
        def reach(M,u,S):
            stack=[u]
            seen={u}
            while stack:
                q=M[stack.pop()]-S-seen
                seen.update(q)
                stack.extend(q)
            return seen
        for S in tests:
            root=min(V-S)
            assert reach(A,root,S)==V-S==reach(B,root,S)
        cert=[]
        for u in range(n):
            for v in sorted(A[u]):
                A[u].remove(v)
                sep=next((tuple(sorted(S)) for S in tests if not {u,v}&S
                          and v not in reach(A,u,S)),None)
                assert sep is not None, (m,u,v)
                cert.append((u,v,sep))
                A[u].add(v)
        degrees=[(len(B[u]),len(A[u])) for u in range(n)]
        assert all(min(d)>=3 and d!=(3,3) for d in degrees)
        print("DIRECT",m,"n,m",N,sum(map(len,A)),"degrees",degrees,
              "intact tests",len(tests),"arc orbit separators",cert,flush=True)

deadline=monotonic()+253
jobs=([(8,t,True,12) for t in (0,1,2,3)]+
      [(9,t,True,32) for t in (3,0,1,2)]+
      [(8,t,False,6) for t in (3,0,1,2)]+
      [(10,t,True,16) for t in (3,0,1,2)])
for n,t,strong,limit in jobs:
    if monotonic()>deadline-2:
        break
    F,E,I,O,counts=build(n,t,strong)
    with Solver(name='g4',bootstrap_with=F) as solver:
        tm=Timer(max(.1,min(limit,deadline-monotonic())),solver.interrupt)
        tm.daemon=True
        tm.start()
        start=monotonic()
        try:
            ans=solver.solve_limited(expect_interrupt=True)
        finally:
            tm.cancel()
            tm.join()
        print("n",n,"overlap",t,"strengthening",strong,"SAT",ans,
              "eligible witness cuts by local separator size",counts,
              "seconds",round(monotonic()-start,2),flush=True)
        if ans:
            model=set(solver.get_model())
            arcs=[e for e,a in E.items() if a in model]
            print("CELL",n,sorted(I),sorted(O),arcs,flush=True)
            direct(n,I,O,arcs)
            break
```
