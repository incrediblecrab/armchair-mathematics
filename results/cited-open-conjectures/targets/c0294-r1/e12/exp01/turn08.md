```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Is the missing weak-order implication even true for a given minimum
# factor? Test its smallest forbidden configuration, not the stronger
# bound of four backward arcs. On A,B a strong B->A witness consists of
# B[j]->A[i] AND B[j+1]->A[i-1]. In a nonmergeable pair the second arc
# follows from an exceptional-color violation (the opposite arc splices).
# If there is a strong witness BOTH ways, neither order of this pair works.
# Rotate both cycles to place the first witness at i=j=0. No color
# permutations or rotations are subsequently assumed for the second witness.

def cycs(s):
    left=set(range(len(s))); ans=[]
    while left:
        u=min(left); p=[]
        while u in left:
            left.remove(u); p.append(u); u=s[u]
        assert u==p[0]
        ans.append(tuple(p))
    return ans

@lru_cache(None)
def der(k):
    return [p for p in permutations(range(k)) if all(i!=j for i,j in enumerate(p))]

def make(a,b,extreme):
    n=a+b
    A=tuple(range(a)); B=tuple(range(a,n))
    P=IDPool()
    e={(u,v):P.id() for u in range(n) for v in range(n) if u!=v}
    col=[[P.id() for _ in range(5)] for u in range(n)]
    F=[]
    for u in range(n):
        F.append(col[u])
        for x,y in combinations(col[u],2): F.append([-x,-y])
        for j in range(1,5):
            F.append([-col[u][j]]+[col[v][j-1] for v in range(u)])
    for j in range(5):
        F.extend(CardEnc.atmost([r[j] for r in col],4,vpool=P,encoding=EncType.seqcounter).clauses)
    for u,v in combinations(range(n),2):
        f,g=e[u,v],e[v,u]
        F.append([-f,-g])
        for j in range(5):
            F.extend(([-col[u][j],-col[v][j],-f],
                      [-col[u][j],-col[v][j],-g],
                      [-col[u][j],col[v][j],f,g]))
    s=tuple(A[1:]+A[:1]+B[1:]+B[:1])
    base={e[u,s[u]] for u in range(n)}
    F.extend([x] for x in sorted(base))
    forced={e[B[0],A[0]],e[B[1],A[-1]]}
    F.extend([x] for x in sorted(forced))
    pos=[]
    for k in range(a):
        for h in range(b):
            z=P.id()
            F.extend(([-z,e[A[k],B[h]]],[-z,e[A[(k+1)%a],B[(h-1)%b]]]))
            pos.append(z)
    F.append(pos)
    # Block short genuine Hamilton reconnections (and improvements in a
    # secondary extremal mode). Generate the asymmetric three-tail moves
    # as well: these remove two tails on one cycle and one on the other.
    for k in (2,3,4):
        for T in combinations(range(n),k):
            if T[0]>=a or T[-1]<a: continue
            for p in der(k):
                succ=list(s)
                for i,j in enumerate(p): succ[T[i]]=s[T[j]]
                if any(succ[u]==u for u in T): continue
                sizes=sorted(map(len,cycs(succ)))
                if len(sizes)==1 or (extreme and len(sizes)==2 and sizes[0]<a):
                    F.append([-e[u,succ[u]] for u in T])
    return F,e,col,s,base,forced

def cycle_finder(out,S):
    root=(S&-S).bit_length()-1
    @lru_cache(None)
    def visit(u,rem):
        if not rem: return () if out[u]>>root&1 else None
        opts=out[u]&rem
        while opts:
            z=opts&-opts; opts-=z; v=z.bit_length()-1
            q=visit(v,rem^z)
            if q is not None: return (v,)+q
        return None
    q=visit(root,S^(1<<root)); visit.cache_clear()
    return None if q is None else (root,)+q

def rup(F,proof):
    with Solver(name='m22',bootstrap_with=F) as ck:
        if ck.get_status() is False: return 0
        count=0
        for line in proof:
            if line.startswith("d"): continue
            cl=list(map(int,line.split()))
            assert cl.pop()==0
            ok,_=ck.propagate(assumptions=[-z for z in cl])
            if ok and ck.get_status() is not False: return None
            count+=1
            if not cl or ck.get_status() is False: return count
            ck.add_clause(cl)
        return count if ck.get_status() is False else None

def test(a,b,extreme,seconds):
    F,e,col,s,base,forced=make(a,b,extreme)
    n=a+b; allv=(1<<n)-1; added=[]; started=monotonic()
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as sl:
        tm=Timer(seconds,sl.interrupt); tm.daemon=True; tm.start()
        try:
            while monotonic()<started+seconds:
                sat=sl.solve_limited(expect_interrupt=True)
                if sat is None: break
                if not sat:
                    pr=sl.get_proof() or []
                    steps=rup(F+added,pr)
                    assert steps is not None
                    return ("UNSAT",len(added),steps,
                            sha256('\n'.join(pr).encode()).hexdigest()[:16])
                M={z for z in sl.get_model() if z>0}
                out=[sum(1<<v for v in range(n) if u!=v and e[u,v] in M)
                     for u in range(n)]
                colors=tuple(next(i for i,z in enumerate(r) if z in M) for r in col)
                assert all(out[u]>>s[u]&1 for u in range(n))
                assert all((out[u]>>v&1)+(out[v]>>u&1)==(colors[u]!=colors[v])
                           for u,v in combinations(range(n),2))
                assert max(Counter(colors).values())<=4
                rev=[(i,j) for i in range(a) for j in range(b)
                     if (out[a+j]>>i&1) and (out[a+(j+1)%b]>>((i-1)%a)&1)]
                fwd=[(i,j) for i in range(a) for j in range(b)
                     if (out[i]>>(a+j)&1) and (out[(i+1)%a]>>(a+(j-1)%b)&1)]
                assert (0,0) in rev and fwd
                q=cycle_finder(out,allv)
                paths=[q] if q is not None else []
                if not paths and extreme:
                    for m in range(3,a):
                        for T in combinations(range(n),m):
                            mask=sum(1<<u for u in T)
                            p=cycle_finder(out,mask)
                            if p is None: continue
                            q=cycle_finder(out,allv^mask)
                            if q is not None:
                                paths=[p,q]; break
                        if paths: break
                if not paths:
                    # Independent endpoint-subset DP confirms non-Hamiltonicity
                    # and counts ALL two-cycle factors. Check whether a DIFFERENT
                    # factor of the same extremal length type admits a weak order.
                    signature=Counter(); good=Counter()
                    def allcycles(mask):
                        start=(mask&-mask).bit_length()-1
                        def dfs(path,rem):
                            if not rem:
                                if out[path[-1]]>>start&1: yield tuple(path)
                                return
                            opts=out[path[-1]]&rem
                            while opts:
                                z=opts&-opts; opts-=z
                                yield from dfs(path+[z.bit_length()-1],rem^z)
                        yield from dfs([start],mask^(1<<start))
                    assert next(allcycles(allv),None) is None
                    for mask in range(1,allv,2):
                        if not 3<=mask.bit_count()<=n-3: continue
                        for U in allcycles(mask):
                            for V in allcycles(allv^mask):
                                typ=tuple(sorted((len(U),len(V))))
                                signature[typ]+=1
                                def weak(X,Y):
                                    return all(not(out[y]>>x&1) or
                                               colors[Y[(j+1)%len(Y)]]==colors[X[i-1]]
                                               for i,x in enumerate(X) for j,y in enumerate(Y))
                                if weak(U,V) or weak(V,U): good[typ]+=1
                    return ("NONORDERABLE FIXED PAIR",len(added),colors,
                            tuple(hex(z) for z in out),fwd[0],
                            sorted(signature.items()),sorted(good.items()))
                assert sorted(v for p in paths for v in p)==list(range(n))
                for p in paths:
                    assert all(out[u]>>v&1 for u,v in zip(p,p[1:]+p[:1]))
                used={e[u,v] for p in paths for u,v in zip(p,p[1:]+p[:1])}
                cl=[-z for z in sorted(used-base-forced)]
                sl.add_clause(cl); added.append(cl)
        finally: tm.cancel()
    return ("timeout",len(added),sl.accum_stats()['conflicts'])

start=monotonic()
for n in range(6,16):
    for a in range(3,n//2+1):
        if monotonic()-start>235: break
        b=n-a
        ans=test(a,b,False,7 if n<12 else 10)
        print("opposite strong witnesses",a,b,ans,flush=True)
        if ans[0]=="NONORDERABLE FIXED PAIR" and a>=4 and monotonic()-start<225:
            ans=test(a,b,True,9)
            print("  lex extremal shorter cycle",a,b,ans,flush=True)
    if monotonic()-start>235: break
```
