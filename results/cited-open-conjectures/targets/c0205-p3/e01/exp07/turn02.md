```python
from itertools import combinations
from multiprocessing import get_context
from time import monotonic
from pysat.solvers import Solver, NoSuchSolverError
from pysat.card import ITotalizer

V = tuple(range(8))
E = tuple((u,v) for u in V for v in V if u != v)
idx = {e:i+1 for i,e in enumerate(E)}
O = (0,1,2)

def cap_clauses(I):
    # A cap subset U must have >=3 external neighbors. If a outgoing
    # matching ports lie in U, any choice of 2-a internal neighbors to
    # delete must leave an internal arc from U to its complement. Also
    # impose the reverse condition, using the incoming ports.
    clauses = set()
    for U in range(1,256):
        W = [v for v in V if not U >> v & 1]
        A = [v for v in V if U >> v & 1]
        for ports,rev in ((O,False),(I,True)):
            k = 2-sum(u in ports for u in A)
            if k < 0:
                continue
            assert len(W)>k
            for Z in combinations(W,k):
                clauses.add(sum(1 << (idx[(b,a) if rev else (a,b)]-1)
                                for a in A for b in W if b not in Z))
    # A private (uniquely hit) clause remains private in a contained
    # inclusion-minimal clause, because every clause must be hit.
    keep = []
    for c in sorted(clauses,key=lambda m:(m.bit_count(),m)):
        if not any(d & c == d for d in keep):
            keep.append(c)
    return [[i+1 for i in range(56) if m>>i&1] for m in keep]

def actual(cap,I):
    N=16
    edges = cap + [(8+v,8+u) for u,v in cap] + [(u,8+u) for u in O] + [(8+v,v) for v in I]
    g=[0]*N
    h=[0]*N
    for u,v in edges:
        g[u] |= 1<<v
        h[v] |= 1<<u
    def reach(g,x,A):
        q = seen = 1<<x
        while q:
            b=q&-q
            new=g[b.bit_length()-1]&A&~seen
            q=(q^b)|new
            seen |= new
        return seen
    bad=[]
    cert={}
    cuts=[(z,65535^sum(1<<v for v in z)) for k in range(3)
          for z in combinations(range(N),k)]
    for z,A in cuts:
        x=(A&-A).bit_length()-1
        assert reach(g,x,A)==A and reach(h,x,A)==A
    assert all(min(a.bit_count(),b.bit_count())>=3 and
               max(a.bit_count(),b.bit_count())>=4 for a,b in zip(g,h))
    for u,v in edges:
        g[u] ^= 1<<v
        for z,A in cuts:
            if u not in z and v not in z and not (reach(g,u,A)>>v & 1):
                cert[u,v]=z
                break
        else:
            bad.append((u,v))
        g[u] |= 1<<v
    return bad,cert

def solve(overlap):
    I=tuple(range(overlap))+tuple(range(3,6-overlap))
    clauses=cap_clauses(I)
    for name in ('cadical195','cadical153','g4'):
        try:
            s=Solver(name=name)
            break
        except NoSuchSolverError:
            pass
    top=56
    def fresh():
        nonlocal top
        top+=1
        return top
    high=[fresh() for _ in V]
    for u in V:
        for xs,k,guard in (([idx[u,v] for v in V if v!=u],4-(u in O),-high[u]),
                           ([idx[v,u] for v in V if v!=u],4-(u in I),high[u])):
            for c in combinations(xs,len(xs)-k+1):
                s.add_clause([guard,*c])
    opportunity=[[] for i in range(57)]
    for c in clauses:
        s.add_clause(c)
        w=fresh()
        # If selected as a witness, the clause contains at most one arc.
        # Prefix indicators give a linear guarded at-most-one encoding.
        prev=c[0]
        for j,x in enumerate(c[1:],1):
            s.add_clause([-w,-prev,-x])
            if j<len(c)-1:
                nxt=fresh()
                s.add_clause([-prev,nxt])
                s.add_clause([-x,nxt])
                prev=nxt
        for e in c:
            opportunity[e].append(w)
    exceptions=[]
    for e in range(1,57):
        t=fresh()
        exceptions.append(t)
        s.add_clause([-e,t,*opportunity[e]])
    # Lex leaders for permutations interchanging two equal-port labels.
    for a,b in combinations(V,2):
        if (a in O,a in I)!=(b in O,b in I):
            continue
        p=list(V)
        p[a],p[b]=b,a
        X=high+list(range(1,57))
        Y=[high[p[u]] for u in V]+[idx[p[u],p[v]] for u,v in E]
        pairs=[(x,y) for x,y in zip(X,Y) if x!=y]
        prefix=[]
        for j,(x,y) in enumerate(pairs):
            s.add_clause([*prefix,x,-y])
            if j+1<len(pairs):
                f=fresh()
                s.add_clause([*prefix,-x,-y,f])
                s.add_clause([*prefix,x,y,f])
                prefix=[-f]
    with ITotalizer(lits=exceptions,ubound=12,top_id=top) as total:
        s.append_formula(total.cnf.clauses)
        print("overlap",overlap,"ports",O,I,"irredundant clauses",len(clauses),
              "solver",name,flush=True)
        for limit in range(13):
            stamp=monotonic()
            ok=s.solve(assumptions=[-total.rhs[limit]])
            print("overlap",overlap,"at most",limit,"unwitnessed cap arcs:",
                  "SAT" if ok else "UNSAT","sec",round(monotonic()-stamp,2),flush=True)
            if not ok:
                continue
            m=set(s.get_model())
            cap=[e for e in E if idx[e] in m]
            bad,cert=actual(cap,I)
            private={xs[0] for c in clauses if len(xs:=[x for x in c if x in m])==1}
            assert [e for e in cap if idx[e] not in private]==[e for e in bad if e[0]<8]
            assert len(bad)==2*limit
            print("EXACT CAP OPTIMUM",overlap,"rows",
                  [sum(1<<v for a,v in cap if a==u) for u in V],
                  "double-cap redundant internal arcs",bad,flush=True)
            if not bad:
                print("COUNTEREXAMPLE endpoint cuts",cert,flush=True)
            break
    s.delete()

# Why this cap optimization applies to arbitrary other bags: let e=u->v
# be critical, Z the deleted cap vertices, T the deleted exterior vertices,
# A the reachable cap vertices from u in (D-e)-(Z union T), and B the other
# surviving cap vertices. Only e crosses A->B. Put a=|A intersect O|,
# b=|B intersect I|. If |T|<min(a,b), an exterior predecessor returning
# to B survives. Delete T and the 3-a cap exits outside A (<=2 deletions).
# Strong connectivity gives a path from the cap to that predecessor; its
# last exit is from A. The exterior suffix followed by the return to B
# contradicts reachability. Thus |Z|+min(a,b)<=2. If a<=b, e uniquely
# hits an outgoing clause for A; otherwise it uniquely hits an incoming
# clause for B. Conversely a uniquely hit clause yields a cut by deleting
# its listed cap vertices and the distinct exterior mates of its ports.
ctx=get_context("fork")
for overlap in range(4):
    p=ctx.Process(target=solve,args=(overlap,))
    p.start()
    p.join(64)
    if p.is_alive():
        p.terminate()
        p.join()
        print("overlap",overlap,"time limit (no UNSAT inference)",flush=True)
    else:
        print("overlap",overlap,"exit",p.exitcode,flush=True)
```
