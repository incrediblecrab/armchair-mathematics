```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def reach(rows, u, live):
    seen = {u}
    todo = [u]
    while todo:
        for v in (rows[todo.pop()] & live) - seen:
            seen.add(v)
            todo.append(v)
    return seen

def certify(rows, A, B):
    n = len(rows)
    D = [{j+c*n for j in r} for c in range(2) for r in rows]
    for c in range(2):
        for a,b in zip(sorted(A), sorted(B)):
            D[c*n+b].add((1-c)*n+a)
    N = set(range(2*n))
    dels = [set(s) for k in range(3) for s in combinations(sorted(N),k)]
    degrees = [(sum(v in r for r in D),len(D[v])) for v in sorted(N)]
    assert all(min(d)>=3 and d!=(3,3) for d in degrees)
    for s in dels:
        L = N-s
        assert all(reach(D,u,L)==L for u in L)
    cuts = {}
    for u in sorted(N):
        for v in sorted(D[u]):
            D[u].remove(v)
            for s in dels:
                if {u,v}&s: continue
                P = reach(D,u,N-s)
                if v not in P:
                    cuts[u,v] = (sorted(P),sorted(s))
                    break
            D[u].add(v)
            assert (u,v) in cuts
    print("HIT", "W", [sorted(r) for r in rows], "A", sorted(A), "B", sorted(B),
          "double", [sorted(r) for r in D], "in,out", degrees,
          "deletion sets", len(dels), "arc:(P,S)", cuts, flush=True)

def experiment(n,x,y,p,seconds):
    start = monotonic()
    V = tuple(range(n))
    X,Y = set(V[:x]),set(V[x:x+y])
    Z = set(V)-X-Y
    assert len(Z)==p
    pool = IDPool()
    var = pool.id
    F = []
    add = F.append
    def am(ls,k):
        ls=list(ls)
        if k<0: add([])
        elif k<len(ls):
            F.extend(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def atleast(ls,k):
        ls=list(ls)
        if k>0:
            for c in combinations(ls,len(ls)-k+1): add(list(c))
    E = {(i,j):var() for i in V for j in V if i!=j}
    A,B = [var() for i in V],[var() for i in V]
    for T in (A,B):
        am(T,3)
        atleast(T,3)
    for i in V:
        for ls,low in (([B[i]]+[E[i,j] for j in V if i!=j],i in X),
                       ([A[i]]+[E[j,i] for j in V if i!=j],i in Y)):
            atleast(ls,3 if low else 4)
            if low: am(ls,3)

    # Re-pairing the triples never changes feasibility: a cut with the
    # surviving mate on one shore sees links in just one direction.
    # Choose the pairing maximizing both light-light and heavy-heavy links.
    def threshold(ls,k):
        z=var()
        if len(ls)<k:
            add([-z])
        else:
            for c in combinations(ls,k): add([z]+[-t for t in c])
            for c in combinations(ls,len(ls)-k+1): add([-z,*c])
        return z
    def mincount(ls,rs):
        result=[]
        for k in (1,2,3):
            a,b,z=threshold(ls,k),threshold(rs,k),var()
            add([-a,-b,z]); add([-z,a]); add([-z,b])
            result.append(z)
        return result
    light=[e for (i,j),e in E.items() if i in X and j in Y]
    H={(i,j):e for (i,j),e in E.items() if i not in X and j not in Y}
    qext=mincount([B[i] for i in sorted(X)],[A[i] for i in sorted(Y)])
    hext=mincount([B[i] for i in V if i not in X],[A[i] for i in V if i not in Y])
    # Forest in the double: h per copy <= n+p-1. Summing degrees gives
    # h-q >= max(x,y)+4p. W-Z needs at least 2-p X->Y arcs when p<2.
    am(list(H.values())+hext,n+p-1)
    am(light+qext,min(x,y)-2*p-1)
    atleast(light,max(0,2-p))

    def lex(left,right):
        pre=[]
        for a,b in zip(left,right):
            if a==b: continue
            add(pre+[-a,b])
            z=var()
            add(pre+[a,b,z]); add(pre+[-a,-b,z])
            pre=[-z]
    for group in (X,Y,Z):
        for i,j in combinations(sorted(group),2):
            def sw(v): return j if v==i else i if v==j else v
            lex([z for v in V for z in (A[v],B[v])]+list(E.values()),
                [z for v in V for z in (A[sw(v)],B[sw(v)])]+[E[sw(u),sw(v)] for u,v in E])

    witnesses={}
    for (u,v),e in H.items():
        P,Q,S,T=([var() for i in V] for _ in range(4))
        out,inc,external=var(),var(),var()
        # out: P lies in W; inc: Q lies in W. The other shore contains
        # the surviving mate. Inactive arc variables use neither shore.
        add([-e,out,inc]); add([-out,-inc]); add([-out,e]); add([-inc,e])
        add([-e,P[u]]); add([-e,Q[v]])
        add([-out]+[P[i] for i in V if i!=u])
        add([-inc]+[Q[i] for i in V if i!=v])
        for i in V:
            add([-P[i],e]); add([-Q[i],e]); add([-P[i],-Q[i]])
            add([-e,P[i],Q[i],S[i]])
            add([-out,-P[i],-B[i],T[i]])
            add([-inc,-Q[i],-A[i],T[i]])
            add([-T[i],external])
        am(S+[external],2)
        am(T,1)
        for (i,j),f in E.items():
            if f!=e and i!=v and j!=u:
                add([-P[i],-Q[j],-f])
        witnesses[u,v]=(P,Q,out,inc)

    # Lemma 2.1: disjoint head shores at a common heavy tail, and
    # disjoint tail shores at a common heavy head. Two shores each
    # containing all but at most one mate vertex cannot be disjoint.
    for ((u,v),(P,Q,o,a)),((s,t),(R,T,b,c)) in combinations(witnesses.items(),2):
        if u==s:
            add([-o,-b])
            for i in V: add([-Q[i],-T[i]])
        if v==t:
            add([-a,-c])
            for i in V: add([-P[i],-R[i]])

    def crossing(U,T):
        return [E[i,j] for i in U for j in T]
    for d in (1,2):
        for S in combinations(V,d):
            live=tuple(i for i in V if i not in S)
            for m in range(1,(1<<len(live))-1):
                k=m.bit_count()
                if n>=10 and min(k,len(live)-k)>2: continue
                U=[i for l,i in enumerate(live) if m>>l&1]
                T=[i for i in live if i not in U]
                cl=crossing(U,T)
                if d==1: add(cl)
                else:
                    add(cl+[B[i] for i in U])
                    add(cl+[A[i] for i in T])
    def missing(rows,aa,bb):
        bad=set()
        for d in (1,2):
            for S in combinations(V,d):
                live=set(V)-set(S)
                rr=[r.copy() for r in rows]+[set(aa)]
                if d==2:
                    live.add(n)
                    for b in bb: rr[b].add(n)
                for root in sorted(live):
                    P=reach(rr,root,live)
                    if P==live: continue
                    Q=live-P
                    U,T=sorted(P-{n}),sorted(Q-{n})
                    assert U and T
                    cl=crossing(U,T)
                    if d==2:
                        cl+=([A[i] for i in T] if n in P else [B[i] for i in U])
                    bad.add(tuple(cl))
        return bad
    models=0
    status="UNKNOWN"
    with Solver(name='cadical195',bootstrap_with=F) as solver:
        while monotonic()-start<seconds:
            solver.conf_budget(1800)
            res=solver.solve_limited()
            if res is None: continue
            if not res:
                status="UNSAT"
                break
            models+=1
            tr=set(l for l in solver.get_model() if l>0)
            rows=[{j for j in V if i!=j and E[i,j] in tr} for i in V]
            aa={i for i in V if A[i] in tr}
            bb={i for i in V if B[i] in tr}
            bad=missing(rows,aa,bb)
            if not bad:
                certify(rows,aa,bb)
                return True
            for cl in bad: solver.add_clause(cl)
        print((n,x,y,p),status,"models",models,"conflicts",solver.accum_stats()['conflicts'],
              "seconds",round(monotonic()-start,2),flush=True)
    return False

def run():
    for n in (9,10,11):
        for p in range(n):
            for x in range(2,(n-p)//2+1):
                y=n-p-x
                if max(0,2-p)>x-2*p-1: continue
                if experiment(n,x,y,p,{9:25,10:21,11:18}[n]): return
run()
```
