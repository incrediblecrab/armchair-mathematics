```python
from itertools import combinations
from time import monotonic
from threading import Timer
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def search(n, overlap, seconds):
    # The mate is intact and strong, or loses one vertex and stays strong.
    # A private cut with the mate on the head side pays for B intersect P;
    # with the mate on the tail side it pays for A intersect Q. The matching
    # indices are immaterial: only one direction crosses either cut.
    t0 = monotonic()
    V = range(n)
    A = set(range(3))
    B = set(range(3-overlap, 6-overlap))
    vp = IDPool()
    new = vp.id
    clauses = []
    add = clauses.append
    def atmost(xs, k):
        if len(xs) > k:
            clauses.extend(CardEnc.atmost(xs, k, vpool=vp, encoding=EncType.seqcounter).clauses)
    E = {(i,j):new() for i in V for j in V if i != j}
    ho, hi = [new() for i in V], [new() for i in V]
    for i in V:
        add([ho[i],hi[i]])
        for xs, h, k in (([E[i,j] for j in V if i!=j], ho[i], 3-(i in B)),
                         ([E[j,i] for j in V if i!=j], hi[i], 3-(i in A))):
            for c in combinations(xs,len(xs)-k+1): add(list(c))
            for c in combinations(xs,len(xs)-k): add([-h,*c])
            for c in combinations(xs,k+1): add([h,*(-l for l in c)])
    # At least four low-out and four low-in vertices in the double (Mader).
    atmost(hi,n-2)
    atmost(ho,n-2)

    # Lex leaders for transpositions preserving both terminal sets. Compare
    # one common word: degree flags first, then the whole adjacency matrix.
    def lex_leader(left,right):
        equal = None
        for x,y in zip(left,right):
            if x == y: continue
            pre = [] if equal is None else [-equal]
            add(pre+[-x,y])
            z = new()
            add(pre+[x,y,z])
            add(pre+[-x,-y,z])
            equal = z
    for i,j in combinations(V,2):
        if (i in A,i in B)!=(j in A,j in B): continue
        def sw(v): return j if v==i else i if v==j else v
        lex_leader([z for v in V for z in (ho[v],hi[v])]+list(E.values()),
                   [z for v in V for z in (ho[sw(v)],hi[sw(v)])]+[E[sw(u),sw(v)] for u,v in E])

    for (u,v), e in E.items():
        P,Q,cost = ([new() for i in V] for _ in range(3))
        headmate = new()
        active = [-e,-ho[u],-hi[v]]
        add(active+[P[u]])
        add(active+[Q[v]])
        for i in V:
            add([-P[i],-Q[i]])
            add([P[i],Q[i],cost[i]])
            if i in B: add([-headmate,-P[i],cost[i]])
            if i in A: add([headmate,-Q[i],cost[i]])
        atmost(cost,2)
        for (i,j),f in E.items():
            if f!=e: add([-P[i],-Q[j],-f])

    # Exact directed-cut constraints. Insert upfront for small orders;
    # at larger orders separate violated constraints at each SAT model.
    cuts = []
    def cut(U,T):
        return [E[i,j] for i in U for j in T]
    def makecuts():
        for d in (1,2):
            for S in combinations(V,d):
                R = sorted(set(V)-set(S))
                for m in range(1,(1<<len(R))-1):
                    U = [v for i,v in enumerate(R) if m>>i&1]
                    T = [v for i,v in enumerate(R) if not (m>>i&1)]
                    if d==1 or (not B.intersection(U) or not A.intersection(T)):
                        yield cut(U,T)
    # d=1: mate replaced by a deleted hub, enforcing strong 2-connectivity
    # of W. d=2: with intact hub, a U->T arc is mandatory if U has no exit
    # or T has no entrance. Singleton shores are already cheap to generate.
    if n<=8: clauses.extend(makecuts())
    solver = Solver(name='cadical195', bootstrap_with=clauses)
    models=0
    def reach(rows,root,live):
        seen={root}
        stack=[root]
        while stack:
            i=stack.pop()
            for j in (rows[i]&live)-seen:
                seen.add(j)
                stack.append(j)
        return seen
    def violations(rows):
        extra=set()
        for d in (1,2):
            for S in combinations(V,d):
                R=set(V)-set(S)
                H=n
                live=R|({H} if d==2 else set())
                rr=[r.copy() for r in rows]+[A.copy()]
                if d==2:
                    for b in B: rr[b].add(H)
                for root in live:
                    seen=reach(rr,root,live)
                    if seen!=live:
                        U=sorted(seen&R)
                        T=sorted(R-seen)
                        assert U and T
                        extra.add(tuple(cut(U,T)))
        return extra
    def fullcheck(rows):
        aa,bb=sorted(A),sorted(B)
        D=[{j+c*n for j in rows[i]} for c in range(2) for i in V]
        for c in range(2):
            for a,b in zip(aa,bb): D[b+c*n].add(a+(1-c)*n)
        N=set(range(2*n))
        dels=[set(s) for l in range(3) for s in combinations(sorted(N),l)]
        deg=[(sum(v in r for r in D),len(D[v])) for v in sorted(N)]
        assert all(min(p)>=3 and p!=(3,3) for p in deg)
        for s in dels:
            live=N-s
            assert all(reach(D,r,live)==live for r in live)
        private={}
        for u in sorted(N):
            for v in sorted(D[u]):
                D[u].remove(v)
                for s in dels:
                    if u in s or v in s: continue
                    p=reach(D,u,N-s)
                    if v not in p:
                        private[u,v]=(sorted(s),sorted(p))
                        break
                D[u].add(v)
                assert (u,v) in private
        return dict(rows=[sorted(r) for r in D],degrees=deg,deletions=len(dels),private=private)
    # A conflict limit provides interruption without relying on asynchronous
    # interrupt support in any particular PySAT backend.
    status='UNKNOWN'
    try:
        while monotonic()-t0 < seconds:
            solver.conf_budget(2500)
            ans=solver.solve_limited()
            if ans is None: continue
            if not ans:
                status='UNSAT'
                break
            models+=1
            truth=set(l for l in solver.get_model() if l>0)
            rows=[{j for j in V if i!=j and E[i,j] in truth} for i in V]
            bad=violations(rows)
            if bad:
                assert n>8
                for c in bad: solver.add_clause(c)
            else:
                status=fullcheck(rows)
                break
        print(n,overlap,status,'models',models,'conflicts',solver.accum_stats()['conflicts'],
              'sec',round(monotonic()-t0,2),flush=True)
        return isinstance(status,dict)
    finally:
        solver.delete()

def run():
    for n in range(6,12):
        for overlap in range(4):
            if search(n,overlap,9): return
run()
```
