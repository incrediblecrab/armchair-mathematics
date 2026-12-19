```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
from threading import Timer
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Complete the opposite-strong-witness test on the only remaining pair
# sizes that can occur in a 20-vertex cycle factor: 16, 17, and 20.
# Totals 18 and 19 leave too few vertices for another cycle.
# A certificate for a pair of size <20 does not presume extendibility.
def formula(a,b):
    n=a+b
    A=tuple(range(a)); B=tuple(range(a,n))
    s=A[1:]+A[:1]+B[1:]+B[:1]
    P=IDPool()
    e={(u,v):P.id() for u in range(n) for v in range(n) if u!=v}
    c=[[P.id() for j in range(5)] for u in range(n)]
    F=[]
    for u in range(n):
        F.append(c[u])
        for x,y in combinations(c[u],2): F.append([-x,-y])
        for j in range(1,5): F.append([-c[u][j]]+[c[v][j-1] for v in range(u)])
    for j in range(5):
        F.extend(CardEnc.atmost([r[j] for r in c],4,vpool=P,encoding=EncType.seqcounter).clauses)
    for u,v in combinations(range(n),2):
        f,g=e[u,v],e[v,u]
        F.append([-f,-g])
        for j in range(5):
            F.extend(([-c[u][j],-c[v][j],-f],[-c[u][j],-c[v][j],-g],
                      [-c[u][j],c[v][j],f,g]))
    base={e[u,s[u]] for u in range(n)}
    fixed=base|{e[B[0],A[0]],e[B[1],A[-1]]}
    for x in sorted(fixed): F.append([x])
    opts=[]
    for i in range(a):
        for j in range(b):
            z=P.id()
            F.extend(([-z,e[A[i],B[j]]],[-z,e[A[(i+1)%a],B[(j-1)%b]]]))
            opts.append(z)
    F.append(opts)

    # A successor permutation of two cycles can become a single cycle
    # only by an odd permutation of the cut heads. With <=4 changed
    # tails these are transpositions and 4-cycles. Test their effect
    # on the cyclically ordered cut segments, rather than all n vertices.
    cnt=Counter()
    for k in (2,4):
        for l in range(1,k):
            h=k-l
            nexttail=tuple((i+1)%l for i in range(l))+tuple(l+(j+1)%h for j in range(h))
            good=[]
            for rest in permutations(range(1,k)):
                ring=(0,)+rest
                p=[0]*k
                for i,j in zip(ring,ring[1:]+ring[:1]): p[i]=j
                q=[nexttail[j] for j in p]
                u=q[0]; length=1
                while u:
                    u=q[u]; length+=1
                if length==k: good.append(tuple(p))
            for X in combinations(A,l):
                for Y in combinations(B,h):
                    T=X+Y
                    for p in good:
                        arcs=tuple((u,s[T[j]]) for u,j in zip(T,p))
                        if any(u==v for u,v in arcs): continue
                        F.append([-e[u,v] for u,v in arcs if e[u,v] not in fixed])
                        cnt[k]+=1
    return F,e,c,s,fixed,cnt

def hamilton(out):
    n=len(out)
    @lru_cache(None)
    def dfs(u,rem):
        if not rem: return () if out[u]&1 else None
        opts=out[u]&rem
        while opts:
            z=opts&-opts; opts-=z; v=z.bit_length()-1
            r=dfs(v,rem^z)
            if r is not None: return (v,)+r
        return None
    r=dfs(0,(1<<n)-2); dfs.cache_clear()
    return None if r is None else (0,)+r

def rup(F,proof):
    with Solver(name='m22',bootstrap_with=F) as ck:
        if ck.get_status() is False: return 0
        count=0
        for line in proof:
            if line.startswith('d'): continue
            q=list(map(int,line.split()))
            assert q and q.pop()==0
            ok,_=ck.propagate(assumptions=[-z for z in q])
            assert not ok or ck.get_status() is False,("failed RUP",count)
            count+=1
            if not q or ck.get_status() is False: return count
            ck.add_clause(q)
        assert ck.get_status() is False,"trace lacks terminal contradiction"
        return count

def run(a,b,limit):
    n=a+b; F,e,c,s,fixed,cnt=formula(a,b); extra=[]; paths=[]
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as sl:
        tm=Timer(limit,sl.interrupt); tm.daemon=True; tm.start()
        try:
            while True:
                ans=sl.solve_limited(expect_interrupt=True)
                if ans is None: return ('timeout',len(paths),sl.accum_stats()['conflicts'])
                if not ans:
                    pr=sl.get_proof() or []
                    steps=rup(F+extra,pr)
                    return ('UNSAT',dict(cnt),steps,sha256('\n'.join(pr).encode()).hexdigest()[:16],paths)
                M={z for z in sl.get_model() if z>0}
                colors=tuple(next(i for i,z in enumerate(row) if z in M) for row in c)
                out=[sum(1<<v for v in range(n) if v!=u and e[u,v] in M) for u in range(n)]
                assert max(Counter(colors).values())<=4
                assert all(out[u]>>s[u]&1 for u in range(n))
                assert all((out[u]>>v&1)+(out[v]>>u&1)==(colors[u]!=colors[v])
                           for u,v in combinations(range(n),2))
                assert out[a]&1 and out[a+1]>>(a-1)&1
                assert any(out[i]>>(a+j)&1 and out[(i+1)%a]>>(a+(j-1)%b)&1
                           for i in range(a) for j in range(b))
                path=hamilton(out)
                if path is None:
                    return ('nonorderable pair',colors,tuple(hex(z) for z in out),len(paths))
                assert len(set(path))==n
                arcs=list(zip(path,path[1:]+path[:1]))
                assert all(out[u]>>v&1 for u,v in arcs)
                cl=[-z for z in sorted({e[u,v] for u,v in arcs}-fixed)]
                sl.add_clause(cl); extra.append(cl)
                paths.append(''.join("0123456789abcdefghij"[v] for v in path))
        finally: tm.cancel()

start=monotonic(); results=Counter()
for n in (20,17,16):
    for a in range(3,n//2+1):
        spare=254-(monotonic()-start)
        if spare<=1: break
        t0=monotonic()
        ans=run(a,n-a,min(spare,18))
        results[n,ans[0]]+=1
        print("opposite strong",a,n-a,ans,"seconds",round(monotonic()-t0,2),flush=True)
print("totals",sorted(results.items()),"elapsed",round(monotonic()-start,1),flush=True)
```
