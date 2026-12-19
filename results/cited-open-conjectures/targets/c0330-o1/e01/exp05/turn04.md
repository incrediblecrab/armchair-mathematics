```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

# Finish the two timeouts by merging the K4 petal with the core.
# Q is now a clique of size s+4, B consists of b=4 or 5 exceptions.
# For b=5 the singleton petal belongs to B and has exactly s neighbors in Q.
def members(x):
    return [i for i in range(x.bit_length()) if x>>i&1]

def witness(nb,b,s):
    n=len(nb)
    B=(1<<b)-1
    Q=((1<<n)-1)^B
    common=[(1<<n)-1]*(1<<b)
    for U in range(1,1<<b):
        u=U&-U
        common[U]=common[U-u]&nb[u.bit_length()-1]
    def path(pool):
        def walk(v,left,seq):
            if len(seq)==5: return seq
            for w in members(nb[v]&left):
                z=walk(w,left^(1<<w),seq+(w,))
                if z: return z
        if pool.bit_count()>=5:
            for v in members(pool):
                z=walk(v,pool^(1<<v),(v,))
                if z: return z
    for U in range(1<<b):
        eligible=Q&common[U]
        possible=sum(1<<i for i in members(U) if U&~(nb[i]|(1<<i))==0)
        t=possible
        while True:
            k=s-t.bit_count()
            if 0<=k<=eligible.bit_count():
                C=sum(1<<i for i in members(eligible)[:k])
                z=path(((U^t)|(Q&~C))&common[t])
                if z: return tuple(members(C|t)),z
            if t==0: break
            t=(t-1)&possible

def solve_profile(b,edges,adj,q,stats,end):
    N=1<<b
    d=[4+x for x in q]
    cl=[all((T&~(1<<i))&~adj[i]==0 for i in members(T)) for T in range(N)]
    def choices(U,forbid):
        return [(U|T,4+T.bit_count(),T) for T in range(N)
                if not T&forbid and cl[T] and all(T&~adj[i]==0 for i in members(U))]
    rowreq=[[] for _ in range(N)]
    cap=[0]*N
    for R in range(1,N):
        cap[R]=min(d[i] for i in members(R))
        rowreq[R]=[choices(1<<i,R) for i in members(R)]
    pairreq=[choices(1<<i|1<<j,1<<i|1<<j) for i,j in combinations(range(b),2)
             if not adj[i]>>j&1]
    lo=[0]*N
    while True:
        old=(cap[:],lo[:])
        for i in range(b):
            rows=[R for R in range(1,N) if R>>i&1]
            low=sum(lo[R] for R in rows)
            high=sum(cap[R] for R in rows)
            if not low<=d[i]<=high: return 'pruned'
            for R in rows:
                cap[R]=min(cap[R],d[i]-low+lo[R])
                lo[R]=max(lo[R],d[i]-high+cap[R]) if cap[R]==old[0][R] else lo[R]
        if sum(cap)<8: return 'pruned'
        # D(W) = number of Q vertices missing at least one member of W.
        # Lower-bound it using exact margins and the largest attainable
        # incidence weights of the remaining row copies.
        lb=[0]*N
        rem=[d[i]-sum(lo[R] for R in range(N) if R>>i&1) for i in range(b)]
        if min(rem)<0: return 'pruned'
        for W in range(1,N):
            k=sum(rem[i] for i in members(W))
            h=[0]*(b+1)
            for R in range(1,N):
                h[(R&W).bit_count()]+=cap[R]-lo[R]
            z=0
            for j in range(b,0,-1):
                take=min(h[j],(k+j-1)//j)
                k-=min(k,take*j)
                z+=take
            if k: return 'pruned'
            lb[W]=max(z+sum(lo[R] for R in range(1,N) if R&W),
                      max(lb[W^(1<<i)] for i in members(W)))
        if any(not any(lb[W]<=k for W,k,T in opts) for opts in pairreq):
            return 'pruned'
        for R in range(1,N):
            if not cap[R]: continue
            for opts in rowreq[R]:
                # For t in T the copies of R are in the union but not
                # in t's individual deficit, hence D(W) >= d[t]+h[R].
                upper=max((min([cap[R]]+[k-d[i] for i in members(T)])
                           for W,k,T in opts if lb[W]<=k),default=0)
                cap[R]=min(cap[R],max(0,upper))
            if cap[R]<lo[R]: return 'pruned'
        if old==(cap,lo): break

    stats['sent to SAT']+=1
    with Solver(name='g4') as S:
        nv=1
        S.add_clause([1])
        def new():
            nonlocal nv
            nv+=1
            return nv
        V={R:[new() for _ in range(cap[R])] for R in range(1,N)}
        for R,vs in V.items():
            for a,c in zip(vs,vs[1:]): S.add_clause([a,-c])
            for v in vs[:lo[R]]: S.add_clause([v])
        for i in range(b):
            ls=[v for R,vs in V.items() if R>>i&1 for v in vs]
            enc=CardEnc.equals(ls,d[i],top_id=nv,encoding=EncType.seqcounter)
            nv=max(nv,enc.nv)
            S.append_formula(enc.clauses)
        vs=sum(V.values(),[])
        enc=CardEnc.atleast(vs,8,top_id=nv,encoding=EncType.seqcounter)
        nv=max(nv,enc.nv)
        S.append_formula(enc.clauses)
        total={}
        def le(W,k):
            nonlocal nv
            if lb[W]>k: return -1
            ls=[v for R,rs in V.items() if R&W for v in rs]
            if len(ls)<=k: return 1
            if W not in total:
                with ITotalizer(lits=ls,ubound=4+b,top_id=nv) as it:
                    nv=max(nv,it.top_id)
                    S.append_formula(it.cnf.clauses)
                    total[W]=list(it.rhs)
            return -total[W][k]
        for R in range(1,N):
            if V[R]:
                for opts in rowreq[R]:
                    S.add_clause([-V[R][0]]+[le(W,k) for W,k,T in opts])
        for opts in pairreq:
            S.add_clause([le(W,k) for W,k,T in opts])
        while monotonic()<end:
            S.conf_budget(3000)
            res=S.solve_limited()
            if res is None: continue
            if not res: return 'exhausted'
            pos=set(x for x in S.get_model() if x>0)
            rows=[R for R,vs in V.items() for v in vs if v in pos]
            s=len(rows)-4
            n=len(rows)+b
            nb=[0]*n
            def flip(i,j):
                nb[i]^=1<<j
                nb[j]^=1<<i
            for i,j in edges: flip(i,j)
            for j,R in enumerate(rows,b):
                for i in range(j):
                    if i>=b or not R>>i&1: flip(i,j)
            assert all((nb[i]>>b).bit_count()==s-q[i] for i in range(b))
            e=sum(x.bit_count() for x in nb)//2
            rhs=s*(s-1)//2+s*(b+4)+(5*(b+4)+1)//6
            assert e<rhs
            if witness(nb,b,s):
                stats['contains target']+=1
            else:
                cert=[]
                for i,j in combinations(range(n),2):
                    if nb[i]>>j&1: continue
                    flip(i,j)
                    w=witness(nb,b,s)
                    flip(i,j)
                    if not w: break
                    cert.append(((i,j),w))
                else:
                    print("COUNTEREXAMPLE",b,s,edges,rows,e,rhs,cert,flush=True)
                    raise SystemExit
                stats['unsaturated']+=1
            S.add_clause([(-v if v in pos else v) for v in vs])
    return 'timeout'

def search(b,secs):
    end=monotonic()+secs
    pairs=list(combinations(range(b),2))
    ps=list(permutations(range(b)))
    idx={e:k for k,e in enumerate(pairs)}
    maps=[[idx[tuple(sorted((p[i],p[j])))] for i,j in pairs] for p in ps]
    stat=Counter()
    for f in range(1<<len(pairs)):
        g=f.bit_count()
        if g < (5 if b==4 else b): continue
        ims=[sum(((f>>k)&1)<<i for i,k in enumerate(mp)) for mp in maps]
        if min(ims)!=f: continue
        aut=[p for p,x in zip(ps,ims) if x==f]
        adj=[0]*b
        edges=[e for k,e in enumerate(pairs) if f>>k&1]
        for i,j in edges:
            adj[i]|=1<<j
            adj[j]|=1<<i
        for q in product(*(range(v.bit_count()) for v in adj)):
            if (b==5 and min(q)!=0) or sum(q)<g+(b==4): continue
            if any(tuple(q[i] for i in p)<q for p in aut): continue
            stat['profiles']+=1
            if monotonic()>=end:
                stat['not started']+=1
                continue
            result=solve_profile(b,edges,adj,q,stat,end)
            stat[result]+=1
    print("b",b,"counts",dict(stat),flush=True)

search(4,45)
search(5,220)
```
