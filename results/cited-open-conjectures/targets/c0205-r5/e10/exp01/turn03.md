```python
from itertools import combinations, combinations_with_replacement, permutations
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def skeletons(x,y,q,t):
    # All simple X->Y skeletons, modulo independent label permutations.
    for b in range(1,min(q,y)+1):
        for a in range(1,min(q,x)+1):
            for r in combinations_with_replacement(range(1,1<<b),a):
                if sum(m.bit_count() for m in r)!=q: continue
                if any(not any(m>>i&1 for m in r) for i in range(b)): continue
                if t==2 and not any(i!=j and (m|h).bit_count()>=2
                                    for i,m in enumerate(r) for j,h in enumerate(r)): continue
                def image(s):
                    return tuple(sorted(sum(1<<s[j] for j in range(b) if m>>j&1) for m in r))
                if all(r<=image(s) for s in permutations(range(b))): yield r,b

def reach(rows,u,live):
    seen={u}
    todo=[u]
    while todo:
        for j in (rows[todo.pop()]&live)-seen:
            seen.add(j)
            todo.append(j)
    return seen

def certify(rows,A,B):
    n=len(rows)
    D=[{j+c*n for j in r} for c in range(2) for r in rows]
    for c in range(2):
        for a,b in zip(sorted(A),sorted(B)): D[c*n+b].add((1-c)*n+a)
    N=set(range(2*n))
    dels=[set(s) for k in range(3) for s in combinations(sorted(N),k)]
    deg=[(sum(v in r for r in D),len(D[v])) for v in sorted(N)]
    assert all(min(d)>=3 and d!=(3,3) for d in deg)
    for S in dels:
        L=N-S
        assert all(reach(D,u,L)==L for u in L)
    cuts={}
    for u in sorted(N):
        for v in sorted(D[u]):
            D[u].remove(v)
            for S in dels:
                if u in S or v in S: continue
                P=reach(D,u,N-S)
                if v not in P:
                    cuts[u,v]=(sorted(P),sorted(S))
                    break
            D[u].add(v)
            assert (u,v) in cuts
    print("HIT", "W",[sorted(r) for r in rows],"A,B",sorted(A),sorted(B),
          "double",[sorted(r) for r in D],"in,out",deg,"deletions",len(dels),
          "arc:(P,S)",cuts,flush=True)

def test(n,x,p,r,b,seconds):
    start=monotonic()
    V=tuple(range(n)); y=n-x-p
    X=V[:x]; Y=V[x:x+y]; Z=V[x+y:]
    R=Y+Z; C=X+Z
    light={(i,x+j) for i,m in enumerate(r) for j in range(b) if m>>j&1}
    q=len(light)
    pool=IDPool(); var=pool.id
    F=[]; add=F.append
    def am(ls,k):
        ls=list(ls)
        if k<0: add([])
        elif k<len(ls): F.extend(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def atleast(ls,k):
        ls=list(ls)
        if k>len(ls): add([])
        elif k>0:
            for c in combinations(ls,len(ls)-k+1): add(list(c))
    E={(i,j):var() for i in V for j in V if i!=j and (i not in X or j not in Y or (i,j) in light)}
    H={(u,v):e for (u,v),e in E.items() if u in R and v in C}
    for ij in light: add([E[ij]])
    A,B=[var() for _ in V],[var() for _ in V]
    for ls in (A,B):
        am(ls,3); atleast(ls,3)
    for i in V:
        for ls,low in (([B[i]]+[f for (u,v),f in E.items() if u==i],i in X),
                       ([A[i]]+[f for (u,v),f in E.items() if v==i],i in Y)):
            atleast(ls,3 if low else 4)
            if low: am(ls,3)
    def count3(ls):
        ans=[]
        for k in (1,2,3):
            z=var(); ans.append(z)
            if k>len(ls): add([-z]); continue
            for c in combinations(ls,k): add([z]+[-t for t in c])
            for c in combinations(ls,len(ls)-k+1): add([-z,*c])
        return ans
    a=count3([A[v] for v in C])
    d=count3([B[u] for u in R])
    hmax=n+p-1
    am(H.values(),hmax)
    # h_int >= max(x,y)+4p+q+3-|A intersect C|-|B intersect R|.
    # If both heavy terminal classes are nonempty, every heavy terminal
    # consumes its own distinct witness slot (re-pair to a heavy neighbor).
    for i in range(4):
        for j in range(4):
            lb=max(x,y)+4*p+q+3-i-j
            ub=hmax if i*j==0 else n+p-i-j
            guard=([-a[i-1]] if i else [])+([a[i]] if i<3 else [])
            guard+=([-d[j-1]] if j else [])+([d[j]] if j<3 else [])
            if lb>ub:
                add(guard)
            else:
                for lits,k in ((list(H.values()),ub),([-z for z in H.values()],len(H)-lb)):
                    if k<len(lits):
                        for cl in CardEnc.atmost(lits,k,vpool=pool,encoding=EncType.seqcounter).clauses:
                            add(guard+cl)

    def lex(s):
        pre=[]
        for a0,b0 in zip([z for v in V for z in (A[v],B[v])]+list(E.values()),
                         [z for v in V for z in (A[s[v]],B[s[v]])]+[E[s[i],s[j]] for i,j in E]):
            if a0==b0: continue
            add(pre+[-a0,b0])
            z=var(); add(pre+[a0,b0,z]); add(pre+[-a0,-b0,z]); pre=[-z]
    for cls in (X,Y,Z):
        for i,j in combinations(cls,2):
            s=list(V); s[i],s[j]=j,i
            if {(s[u],s[v]) for u,v in light}==light: lex(s)
    for per in permutations(range(b)):
        if all(i==j for i,j in enumerate(per)): continue
        masks=[sum(1<<per[j] for j in range(b) if m>>j&1) for m in r]
        if sorted(masks)!=list(r): continue
        s=list(V)
        for m in set(r):
            for i,j in zip((i for i,h in enumerate(masks) if h==m),(i for i,h in enumerate(r) if h==m)):
                s[i]=j
        for i,j in enumerate(per): s[x+i]=x+j
        lex(s)

    # Internal heavy graph is a forest. Four-cycle exclusions are cheap.
    for u,w in combinations(R,2):
        for v,t in combinations(C,2):
            es=[(u,v),(w,v),(u,t),(w,t)]
            if all(e in H for e in es): add([-H[e] for e in es])
    witnesses={}
    for (u,v),e in H.items():
        P,Q,S,T=([var() for _ in V] for k in range(4))
        o,inc,ex=var(),var(),var()
        add([-e,o,inc]); add([-o,-inc]); add([-o,e]); add([-inc,e])
        add([-e,P[u]]); add([-e,Q[v]])
        add([-o]+[P[i] for i in V if i!=u])
        add([-inc]+[Q[i] for i in V if i!=v])
        add([-o,-B[u],-a[0]]); add([-inc,-A[v],-d[0]])
        # Saturation in the capped graph: q forward arcs, p gateways and
        # the hub are three resources, each used by a different path from
        # any X vertex to any Y vertex. None can use a heavy reverse arc.
        if q+p==2:
            pure=var()
            for i in X: add([-pure,-P[i]])
            for j in Y: add([pure,-Q[j]])
        for i in V:
            add([-P[i],e]); add([-Q[i],e]); add([-P[i],-Q[i]])
            add([-e,P[i],Q[i],S[i]])
            add([-o,-P[i],-B[i],T[i]])
            add([-inc,-Q[i],-A[i],T[i]])
            add([-T[i],ex])
        am(S+[ex],2); am(T,1)
        for (i,j),f in E.items():
            if f!=e and i!=v and j!=u: add([-P[i],-Q[j],-f])
        witnesses[u,v]=(P,Q,o,inc)
    for ((u,v),(P,Q,o,i)),((w,t),(PP,QQ,oo,ii)) in combinations(witnesses.items(),2):
        if u==w:
            add([-o,-oo])
            for j in V: add([-Q[j],-QQ[j]])
        if v==t:
            add([-i,-ii])
            for j in V: add([-P[j],-PP[j]])

    def crossing(U,T):
        return [E[i,j] for i in U for j in T if (i,j) in E]
    # Preload every nontrivial cut not already covered by a fixed light arc.
    for k in (1,2):
        for S in combinations(V,k):
            L=tuple(i for i in V if i not in S)
            for m in range(1,(1<<len(L))-1):
                U={i for j,i in enumerate(L) if m>>j&1}
                T=set(L)-U
                if any(i in U and j in T for i,j in light): continue
                cl=crossing(sorted(U),sorted(T))
                if k==1: add(cl)
                else:
                    add(cl+[B[i] for i in sorted(U)])
                    add(cl+[A[i] for i in sorted(T)])
    with Solver(name='cadical195',bootstrap_with=F) as solver:
        while monotonic()-start<seconds:
            solver.conf_budget(1800)
            res=solver.solve_limited()
            if res is None: continue
            if not res: return 'UNSAT'
            tr={z for z in solver.get_model() if z>0}
            rows=[{j for (u,j),f in E.items() if u==i and f in tr} for i in V]
            certify(rows,{v for v in V if A[v] in tr},{v for v in V if B[v] in tr})
            return 'HIT'
    return 'UNKNOWN'

def run():
    start=monotonic()
    profiles=[(11,4,1),(11,4,0),(10,5,0),(11,5,1),(11,5,0)]
    jobs=[]
    for n,x,p in profiles:
        for q in range(2-p,x-2*p):
            for r,b in skeletons(x,n-p-x,q,2-p):
                jobs.append((n,x,p,r,b))
    print("skeleton jobs",len(jobs),flush=True)
    for idx,job in enumerate(jobs):
        remaining=280-(monotonic()-start)
        if remaining<1: break
        t=monotonic()
        result=test(*job,max(1,remaining/(len(jobs)-idx)))
        print(job,result,round(monotonic()-t,2),flush=True)
        if result=='HIT': break
run()
```
