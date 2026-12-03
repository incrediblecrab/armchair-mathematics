```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def canonical_q(a,b,Q):
    rows = [sum(1<<j for i,j in Q if i==x) for x in range(a)]
    cols = [sum(1<<i for i,j in Q if j==y) for y in range(b)]
    todo = set(range(a))
    sig = [(0,1,())]*cols.count(0)
    while todo:
        A = {min(todo)}
        while True:
            B = sorted({j for i in A for j in range(b) if rows[i]>>j&1})
            AA = {i for i in todo if any(cols[j]>>i&1 for j in B)} | A
            if AA==A: break
            A=AA
        form=min(tuple(sorted(sum(((rows[i]>>j)&1)<<z for z,j in enumerate(P))
                                  for i in A)) for P in permutations(B))
        sig.append((len(A),len(B),form))
        todo-=A
    return tuple(sorted(sig))

def cases(n,k):
    for a in range(k+1,n+1):
        for b in range(a,n-a+1):
            p=n-a-b
            t=max(0,k-p)
            fixed={(i,i) for i in range(t)}
            free=sorted({(i,j) for i in range(a) for j in range(b)}-fixed)
            for q in range(t,a-(k-1)*p):
                seen=set()
                for extra in combinations(free,q-t):
                    Q=fixed.union(extra)
                    sig=canonical_q(a,b,Q)
                    if sig not in seen:
                        seen.add(sig)
                        yield a,b,p,q,len(seen)-1,Q

def check(n,k,arcs):
    V=set(range(n))
    out=[{j for i,j in arcs if i==v} for v in range(n)]
    inc=[{i for i,j in arcs if j==v} for v in range(n)]
    def walk(adj,u,live,skip=None):
        seen={u}
        todo=[u]
        while todo:
            i=todo.pop()
            for j in adj[i]&live-seen:
                if (i,j)!=skip:
                    seen.add(j)
                    todo.append(j)
        return seen
    blockers={}
    cnt=0
    for z in range(k):
        for S in combinations(range(n),z):
            live=V-set(S)
            root=min(live)
            for reverse,adj in [(False,out),(True,inc)]:
                L=walk(adj,root,live)
                if L!=live:
                    return (live-L,L) if reverse else (L,live-L)
            cnt+=1
            if z==k-1:
                for i,j in arcs-blockers.keys():
                    if i in live and j in live and j not in walk(out,i,live,(i,j)):
                        blockers[i,j]=S
    pairs=[(len(inc[i]),len(out[i])) for i in range(n)]
    assert len(blockers)==len(arcs) and all(v!=(k,k) for v in pairs)
    print("VERIFIED HIT",n,k,"arcs",sorted(arcs),"degrees(in,out)",pairs,
          "deletions",cnt,"blockers",sorted(blockers.items()),flush=True)
    return None

def search(n,k,a,b,Q,seconds):
    p=n-a-b
    t=max(0,k-p)
    q=len(Q)
    I=list(range(n))
    X=I[:a]; Y=I[a:a+b]; HR=I[a:]; HC=X+I[a+b:]
    H=[(i,j) for i in HR for j in HC if i!=j]
    B={(i,a+j) for i,j in Q}
    pool=IDPool()
    d={(i,j):pool.id() for i in I for j in I if i!=j}
    C=[]
    def card(v,lo,hi):
        v=list(v)
        if lo>hi or lo>len(v) or hi<0:
            C.append([]);return
        if lo>0: C.extend(CardEnc.atleast(v,bound=lo,vpool=pool,encoding=EncType.seqcounter).clauses)
        if hi<len(v): C.extend(CardEnc.atmost(v,bound=hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    def amo(v):
        for i,j in combinations(v,2): C.append([-i,-j])
    def lex(f,g):
        pre=[]
        for u,v in zip(f,g):
            if u==v:continue
            C.append(pre+[-u,v])
            w=pool.id()
            C.append(pre+[-u,-v,w]);C.append(pre+[u,v,w])
            pre=[-w]
    hmin=q+k*p+b+p
    hmax=n+p-1
    ex=hmax-q-k*p
    for i in X:
        for j in Y:
            C.append([d[i,j] if (i,j) in B else -d[i,j]])
    possible={e:v for e,v in d.items() if not(e[0] in X and e[1] in Y) or e in B}
    card([d[e] for e in H],hmin,hmax)
    for i in I:
        card([v for (u,j),v in possible.items() if u==i],k+(i not in X),
             k if i in X else k+1+ex-(b+p))
        card([v for (u,j),v in possible.items() if j==i],k+(i not in Y),
             k if i in Y else k+1+ex-(a+p))
    for i,j in combinations(X,2):
        if all(((i,y) in B)==((j,y) in B) for y in Y):
            lex([d[y,i] for y in HR],[d[y,j] for y in HR])
    for i,j in combinations(Y,2):
        if all(((x,i) in B)==((x,j) in B) for x in X):
            lex([d[i,x] for x in HC],[d[j,x] for x in HC])
    single=[j for i,j in sorted(B) if sum((i,y) in B for y in Y)==1
            and sum((x,j) in B for x in X)==1]
    for i,j in zip(single,single[1:]):
        card([d[i,x] for x in HC]+[-d[j,x] for x in HC],0,len(HC))

    # Order the heavy bipartite vertices so every vertex has at most one
    # later neighbor. Such an order exists precisely for a forest.
    nodes=len(HR)+len(HC)
    order={(x,y):pool.id() for x,y in combinations(range(nodes),2)}
    for x,y,z in combinations(range(nodes),3):
        xy,yz,xz=order[x,y],order[y,z],order[x,z]
        C.extend([[-xy,-yz,xz],[xy,yz,-xz]])
    later=[[] for _ in range(nodes)]
    for i,j in H:
        x=HR.index(i); y=len(HR)+HC.index(j)
        u,v=pool.id(),pool.id()
        C.extend([[-d[i,j],-order[x,y],u],[-d[i,j],order[x,y],v]])
        later[x].append(u);later[y].append(v)
    for row in later: amo(row)
    for y in range(1,nodes): C.append([-order[0,y]])
    for i,u in combinations(HR,2):
        common=[j for j in HC if (i,j) in d and (u,j) in d]
        for j,v in combinations(common,2):
            C.append([-d[i,j],-d[u,j],-d[i,v],-d[u,v]])
    if hmin==hmax:
        for i in HR:C.append([d[u,j] for u,j in H if u==i])
        for j in HC:C.append([d[i,v] for i,v in H if v==j])

    T={(i,j):pool.id() for i in Y for j in X}
    card(T.values(),t,t)
    for e,w in T.items(): C.append([-w,d[e]])
    for i in Y: amo([T[i,j] for j in X])
    for j in X: amo([T[i,j] for i in Y])

    # Symbolic private rectangle for each nonmatching heavy 1. Fixing M
    # to the identity loses no matrix because column labels are arbitrary.
    # L and R are its two disjoint sides; the other labels form the blocker.
    left={};right={}
    for e in H:
        i,j=e
        v=d[e]
        L={i:v}; R={j:v}; S=[]
        for z in I:
            if z in e:continue
            l,r,s=pool.id(),pool.id(),pool.id()
            L[z]=l;R[z]=r;S.append(s)
            C.extend([[-v,l,r,s],[-l,-r],[-l,v],[-r,v]])
        card(S,0,k-1)
        C.extend([[-v]+[w for z,w in L.items() if z!=i],
                  [-v]+[w for z,w in R.items() if z!=j]])
        for (u,y),w in possible.items():
            if (u,y)!=e and u in L and y in R:
                C.append([-L[u],-R[y]]+([] if (u,y) in B else [-w]))
        if e in T:
            C.append([-v,T[e]]+[w for z,w in L.items() if z not in Y]+
                     [w for z,w in R.items() if z not in X])
        left[e]=L;right[e]=R
    # Simultaneously choose fragments with the paper's Lemma 2.1.
    for z in I:
        for j in HC: amo([L[z] for (u,y),L in left.items() if y==j and z in L])
        for i in HR: amo([R[z] for (u,y),R in right.items() if u==i and z in R])

    until=monotonic()+seconds
    rounds=0
    with Solver(name='g4',bootstrap_with=C) as s:
        while monotonic()<until:
            timer=Timer(max(.01,until-monotonic()),s.interrupt)
            timer.start()
            try: status=s.solve_limited(expect_interrupt=True)
            finally: timer.cancel();timer.join()
            if status is False:return 'UNSAT',rounds
            if status is None:return 'UNKNOWN',rounds
            model=set(s.get_model())
            cut=check(n,k,{e for e,v in d.items() if v in model})
            if cut is None:return 'HIT',rounds
            L,R=cut
            s.add_clause([d[i,j] for i in sorted(L) for j in sorted(R)])
            rounds+=1
    return 'UNKNOWN',rounds

jobs=[]
for n,k in [(11,3),(12,4),(12,3)]:
    for a,b,p,q,idx,Q in cases(n,k):
        if n==11 and (a,b,p,q,idx) not in [(4,7,0,3,0),(5,5,1,2,0),(5,6,0,4,3)]:
            continue
        jobs.append((n,k,a,b,p,q,idx,Q))
start=monotonic()
hist=Counter()
for jobno,(n,k,a,b,p,q,idx,Q) in enumerate(jobs):
    budget=min(9.0,max(.25,(255-(monotonic()-start))/(len(jobs)-jobno)))
    now=monotonic()
    status,rounds=search(n,k,a,b,Q,budget)
    hist[n,k,status]+=1
    print((n,k,a,b,p,q,idx),status,"intact cuts added",rounds,"s",round(monotonic()-now,2),flush=True)
    if status=='HIT':break
print("totals for this run",sorted(hist.items()))
```
