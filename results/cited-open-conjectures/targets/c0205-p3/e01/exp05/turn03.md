```python
from itertools import combinations, permutations
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

# Zero-redundancy decision problem, still for matched three-gate chambers.
# Use consequences of rewiring the matching, not a prescribed chamber generator.
def build(n,t):
    V = range(n)
    I = set(range(3))
    O = set(range(t)) | set(range(3,6-t))
    clauses = []
    top = 0
    def var():
        nonlocal top
        top += 1
        return top
    def conj(lits):
        v = var()
        clauses.extend([[-v,x] for x in lits])
        clauses.append([v]+[-x for x in lits])
        return v
    def thresholds(lits,maximum):
        nonlocal top
        with ITotalizer(lits=lits,ubound=maximum-1,top_id=top) as z:
            clauses.extend(z.cnf.clauses)
            top = z.top_id
            return list(z.rhs)
    A = {(u,v):var() for u in V for v in V if u!=v}
    r = [var() for u in V]
    c = [var() for u in V]
    def require(X,d,guard=[]):
        clauses.extend(guard+list(J) for J in combinations(X,len(X)-d+1))
    for u in V:
        clauses.append([r[u],c[u]])
        for X,port,high in (([A[u,v] for v in V if v!=u],u in O,r[u]),
                            ([A[v,u] for v in V if v!=u],u in I,c[u])):
            d = 3-int(port)
            require(X,d)
            require(X,d+1,[-high])
            clauses.extend([high]+[-x for x in J] for J in combinations(X,d+1))
    P = [conj([r[u],c[u]]) for u in V]
    H = {(u,v):conj([a,r[u],c[v]]) for (u,v),a in A.items()}
    Q = [conj([a,-r[u],-c[v]]) for (u,v),a in A.items()]

    # All matchings work or none do: after s and s' local deletions,
    # x reaches >=3-s exits and y is reached from >=3-s' entries.
    # These sets intersect across the seam when s+s'<=2.
    # For ANY matching, h <= r+s-1 per cell by the heavy-arc forest
    # theorem on the ring. Degree counting gives h-q >= max(r,s)+3p.
    # Thus 2q+5p <= n-2, including seam low-to-low arcs in q.
    pmax = (n-2)//5
    p_rhs = thresholds(P,pmax+1)
    clauses.append([-p_rhs[pmax]])
    q_rhs = thresholds(Q,(n-2)//2+1)
    xo = thresholds([-r[u] for u in sorted(O)],3)
    yi = thresholds([-c[v] for v in sorted(I)],3)
    for pval in range(pmax+1):
        bound = (n-2-5*pval)//2
        for j in range(4):
            guard = ([-p_rhs[pval-1]] if pval else [])
            if j:
                guard += [-xo[j-1],-yi[j-1]]
            if bound-j>=0:
                guard.append(-q_rhs[bound-j])
            clauses.append(guard)

    # Internal heavy components cannot contain both a heavy exit tail and
    # a heavy entry head: matching these two ports closes a heavy cycle
    # across repeated cells. Furthermore either all heavy exit tails are
    # in distinct components or all heavy entry heads are. Otherwise two
    # pairs of ports can be matched to create a cycle in two adjacent cells.
    label = [var() for _ in range(2*n)]
    side = var()
    for u in O:
        clauses.append([-r[u],label[u]])
    for v in I:
        clauses.append([-c[v],-label[n+v]])
    parents = [[] for _ in range(2*n)]
    for (u,v),h in H.items():
        w = n+v
        clauses.extend([[-h,-label[u],label[w]],[-h,label[u],-label[w]]])
        a,b = var(),var()
        clauses.append([-h,a,b])
        parents[u].append(a)
        parents[w].append(b)
        if u in O:
            clauses.append([-side,-a])
        if v in I:
            clauses.append([side,-b])
    for X in parents:
        clauses.extend([-a,-b] for a,b in combinations(X,2))

    # Full fan cuts. Only cuts with |S|=2 are needed apart from the
    # min-degree constraints: move any exit in L (resp. entry in R) into S
    # until none remain or that side is a singleton. The latter is a
    # degree constraint and cannot witness a genuinely heavy arc.
    private = {e:[] for e in A}
    kcuts = npriv = 0
    for i,j in combinations(V,2):
        live = [u for u in V if u!=i and u!=j]
        for z in range(1,(1<<len(live))-1):
            L = [u for b,u in enumerate(live) if (z>>b)&1]
            R = [u for b,u in enumerate(live) if not (z>>b)&1]
            if not (O.isdisjoint(L) or I.isdisjoint(R)):
                continue
            cross = [(u,v) for u in L for v in R]
            clauses.append([A[e] for e in cross])
            kcuts += 1
            # Maximum remaining degree when all but a single crossing
            # arc are forbidden. These bounds prune impossible witnesses.
            bo = {u:len(L)+1+int(u in O) for u in L}
            bi = {v:len(R)+1+int(v in I) for v in R}
            possible = [(u,v) for u,v in cross if bo[u]>=3 and bi[v]>=3
                        and all(b>=3 or x==u for x,b in bo.items())
                        and all(b>=3 or y==v for y,b in bi.items())]
            if not possible:
                continue
            w = var()
            npriv += 1
            clauses.append([-w]+[H[e] for e in possible])
            ps = set(possible)
            # If w holds there is exactly one crossing, and it is heavy.
            # Encode at-most-one by selecting its tail and head separately.
            tl = {u:var() for u in L} if len(L)>1 else {}
            hd = {v:var() for v in R} if len(R)>1 else {}
            for sel in (tl,hd):
                clauses.extend([-a,-b] for a,b in combinations(sel.values(),2))
            for u,v in cross:
                a = A[u,v]
                if (u,v) not in ps:
                    clauses.append([-w,-a])
                else:
                    private[u,v].append(w)
                    if tl:
                        clauses.append([-w,-a,tl[u]])
                    if hd:
                        clauses.append([-w,-a,hd[v]])
            for u in tl:
                if bo[u]==3:
                    clauses.append([-w,-r[u],tl[u]])
            for v in hd:
                if bi[v]==3:
                    clauses.append([-w,-c[v],hd[v]])
    for e,h in H.items():
        clauses.append([-h]+private[e])

    def lex(X,Y):
        pairs = [(x,y) for x,y in zip(X,Y) if x!=y]
        prefix=[]
        for i,(x,y) in enumerate(pairs):
            clauses.append(prefix+[-x,y])
            if i+1<len(pairs):
                g=var()
                clauses.extend([prefix+[x,y,g],prefix+[-x,-y,g]])
                prefix=[-g]
    vec = r+c+list(A.values())
    def perm(p,rev):
        lex(vec,([c[p[u]] for u in V]+[r[p[u]] for u in V] if rev else
                 [r[p[u]] for u in V]+[c[p[u]] for u in V])+
            [A[p[v],p[u]] if rev else A[p[u],p[v]] for u,v in A])
    for u,v in combinations(V,2):
        if (u in I,u in O)==(v in I,v in O):
            p=list(V)
            p[u],p[v]=v,u
            perm(p,False)
    p=list(V)
    for u,v in zip(sorted(I-O),sorted(O-I)):
        p[u],p[v]=v,u
    perm(p,True)
    return clauses,A,I,O,(top,len(clauses),kcuts,npriv)

def verify(A,I,O,n):
    for m in (2,3):
        N=n*m
        E={(j*n+u,j*n+v) for j in range(m) for u,v in A}
        E.update((j*n+u,((j+1)%m)*n+v) for j in range(m)
                 for u,v in zip(sorted(O),sorted(I)))
        rows=[{v for a,v in E if a==u} for u in range(N)]
        cols=[{u for u,b in E if b==v} for v in range(N)]
        assert all(min(len(x),len(y))>=3 and (len(x),len(y))!=(3,3)
                   for x,y in zip(rows,cols))
        cuts=[set(s) for j in range(3) for s in combinations(range(N),j)]
        def reach(M,x,S):
            seen={x}
            stack=[x]
            while stack:
                y=stack.pop()
                new=M[y]-S-seen
                stack.extend(new)
                seen.update(new)
            return seen
        for S in cuts:
            x=min(set(range(N))-S)
            assert len(reach(rows,x,S))==len(reach(cols,x,S))==N-len(S)
        cert=[]
        for u,v in sorted(E):
            if u>=n:
                continue
            rows[u].remove(v)
            s=next((S for S in cuts if u not in S and v not in S
                    and v not in reach(rows,u,S)),None)
            assert s is not None, (m,u,v)
            cert.append((u,v,sorted(s)))
            rows[u].add(v)
        print("DIRECT",m,"order",N,"size",len(E),"intact",len(cuts),
              "orbit certificates",cert,flush=True)

deadline=monotonic()+240
for n,t,limit in ([(7,0,6)]+[(8,t,25) for t in (0,3,1,2)]
                  +[(9,t,22) for t in (0,3,1,2)]
                  +[(10,t,8) for t in (0,3,1,2)]):
    if monotonic()>deadline-3:
        break
    cnf,av,I,O,size=build(n,t)
    with Solver(name='g4',bootstrap_with=cnf) as s:
        timer=Timer(max(.1,min(limit,deadline-monotonic())),s.interrupt)
        timer.daemon=True
        timer.start()
        start=monotonic()
        try:
            ok=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("n",n,"overlap",t,"zero-redundancy",ok,"encoding",size,
              "sec",round(monotonic()-start,2),flush=True)
        if ok:
            model=set(s.get_model())
            edges=[e for e,a in av.items() if a in model]
            print("CANDIDATE",n,sorted(I),sorted(O),edges,flush=True)
            verify(edges,I,O,n)
            break
```
