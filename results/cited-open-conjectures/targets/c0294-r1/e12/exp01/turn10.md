```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Close the gap between pairwise orderability and a global ordering.
# Choose a factor with the fewest cycles. On each pair select a direction
# X -> Y such that every backward arc v -> u (v in Y, u in X) satisfies
# color(succ(v)) == color(pred(u)). Turns 8-9 tested existence of such
# a direction for every possible size pair. A cyclic tournament of
# selected directions has a directed TRIANGLE. Test only that triangle:
# can three weak preferences be cyclic without a factor improvement?
#
# No strict forward witnesses are required here, even for tied pairs.
# Up to cycling the names and reversing the whole digraph, lengths can
# be sorted; reversal swaps successor/predecessor and all preferences.

def circuits(p):
    rem=set(range(len(p))); count=0
    while rem:
        u=min(rem); count+=1
        while u in rem:
            rem.remove(u); u=p[u]
    return count

@lru_cache(None)
def improving(mult):
    # Compress each retained base-cycle segment to its ending cut tail.
    # Reassign tail i to the former head of tail p[i]. The next cut tail
    # then encountered is g[p[i]]. Counting cycles here is exact.
    g=[]; left=0
    for m in mult:
        g.extend(left+(j+1)%m for j in range(m))
        left+=m
    old=sum(m>0 for m in mult)
    return tuple(p for p in permutations(range(left))
                 if all(i!=j for i,j in enumerate(p)) and
                 circuits([g[j] for j in p])<old)

def build(lens):
    a,b,d=lens; n=sum(lens); P=IDPool()
    B=(tuple(range(a)),tuple(range(a,a+b)),tuple(range(a+b,n)))
    s=tuple(v for C in B for v in C[1:]+C[:1])
    pred=tuple(s.index(u) for u in range(n))
    e={(u,v):P.id() for u in range(n) for v in range(n) if u!=v}
    col=[[P.id() for _ in range(5)] for u in range(n)]
    F=[]
    for u in range(n):
        F.append(col[u])
        for x,y in combinations(col[u],2): F.append([-x,-y])
        for k in range(1,5):
            F.append([-col[u][k]]+[col[v][k-1] for v in range(u)])
    for k in range(5):
        F.extend(CardEnc.atmost([r[k] for r in col],4,vpool=P,
                                encoding=EncType.seqcounter).clauses)
    # Lexicographically smallest concatenation over rotations and color
    # relabelings satisfies both the restricted-growth rule and these units.
    for C in B:
        for v in C[1:]:
            for k in range(1,5):
                F.append([-col[C[0]][k]]+col[v][k:])
    for u,v in combinations(range(n),2):
        f,h=e[u,v],e[v,u]
        F.append([-f,-h])
        for k in range(5):
            F.extend(([-col[u][k],-col[v][k],-f],
                      [-col[u][k],-col[v][k],-h],
                      [-col[u][k],col[v][k],f,h]))
    base={e[u,s[u]] for u in range(n)}
    for z in sorted(base): F.append([z])
    for C,D in zip(B,B[1:]+B[:1]):
        for u in C:
            for v in D:
                for k in range(5):
                    F.append([-e[v,u],-col[s[v]][k],col[pred[u]][k]])
    switches=Counter()
    for k in (2,3,4):
        for mult in product(range(k+1),repeat=3):
            if sum(mult)!=k or any(m>len(C) for m,C in zip(mult,B)): continue
            pp=improving(mult)
            if not pp: continue
            for pieces in product(*(combinations(C,m) for C,m in zip(B,mult))):
                T=sum(pieces,())
                for p in pp:
                    arcs=[(u,s[T[j]]) for u,j in zip(T,p)]
                    if any(u==v for u,v in arcs): continue
                    F.append([-e[u,v] for u,v in arcs])
                    switches[k]+=1
    return F,B,s,pred,e,col,base,switches

def hamilton(out,S,s):
    root=(S&-S).bit_length()-1
    @lru_cache(None)
    def dfs(u,rem):
        if not rem: return () if out[u]>>root&1 else None
        opts=out[u]&rem
        while opts:
            z=1<<s[u] if opts>>s[u]&1 else opts&-opts
            opts-=z; v=z.bit_length()-1
            r=dfs(v,rem^z)
            if r is not None: return (v,)+r
        return None
    r=dfs(root,S^(1<<root)); dfs.cache_clear()
    return None if r is None else (root,)+r

def rup(F,proof):
    with Solver(name='m22',bootstrap_with=F) as ck:
        if ck.get_status() is False: return 0
        count=0
        for line in proof:
            if line.startswith('d'): continue
            cl=list(map(int,line.split()))
            assert cl and cl.pop()==0
            ok,_=ck.propagate(assumptions=[-z for z in cl])
            assert not ok or ck.get_status() is False,("failed RUP",count)
            count+=1
            if not cl or ck.get_status() is False: return count
            ck.add_clause(cl)
        assert ck.get_status() is False, "no terminal contradiction"
        return count

def test(lens,limit):
    F,B,s,pred,e,col,base,sw=build(lens)
    n=sum(lens); allv=(1<<n)-1; extra=[]; paths=[]
    masks=[sum(1<<u for u in C) for C in B]
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as sl:
        tm=Timer(limit,sl.interrupt); tm.daemon=True; tm.start()
        try:
            while True:
                ans=sl.solve_limited(expect_interrupt=True)
                if ans is None:
                    return ('timeout',len(paths),sl.accum_stats()['conflicts'])
                if not ans:
                    pr=sl.get_proof() or []
                    steps=rup(F+extra,pr)
                    return ('UNSAT',tuple(sw[k] for k in (2,3,4)),len(paths),steps,
                            sha256('\n'.join(pr).encode()).hexdigest()[:16])
                M={z for z in sl.get_model() if z>0}
                colors=tuple(next(k for k,z in enumerate(r) if z in M) for r in col)
                out=[sum(1<<v for v in range(n) if v!=u and e[u,v] in M)
                     for u in range(n)]
                assert max(Counter(colors).values())<=4
                assert all(out[u]>>s[u]&1 for u in range(n))
                assert all((out[u]>>v&1)+(out[v]>>u&1)==(colors[u]!=colors[v])
                           for u,v in combinations(range(n),2))
                assert all(not(out[v]>>u&1) or colors[s[v]]==colors[pred[u]]
                           for C,D in zip(B,B[1:]+B[:1]) for u in C for v in D)
                improve=[]
                for S in sorted((masks[0]|masks[1],masks[0]|masks[2],
                                 masks[1]|masks[2],allv),key=int.bit_count):
                    path=hamilton(out,S,s)
                    if path is not None:
                        improve=[path]; break
                if not improve:
                    # Even a new two-cycle factor of the union improves
                    # the original three, regardless of its lengths.
                    for k in range(3,n//2+1):
                        for U in combinations(range(n),k):
                            if 2*k==n and U[0]!=0: continue
                            S=sum(1<<u for u in U)
                            p=hamilton(out,S,s)
                            if p is None: continue
                            q=hamilton(out,allv^S,s)
                            if q is not None:
                                improve=[p,q]; break
                        if improve: break
                if not improve:
                    return ('irreducible weak triangle',colors,tuple(hex(z) for z in out))
                used=set()
                for path in improve:
                    assert len(path)==len(set(path))
                    for u,v in zip(path,path[1:]+path[:1]):
                        assert out[u]>>v&1
                        used.add(e[u,v])
                cl=[-z for z in sorted(used-base)]
                sl.add_clause(cl); extra.append(cl); paths.append(improve)
        finally: tm.cancel()

start=monotonic(); stats=Counter(); unresolved=[]; steps=blockers=0
types=[(a,b,n-a-b) for n in (*range(9,18),20)
       for a in range(3,n//3+1) for b in range(a,(n-a)//2+1)]
print("admissible unordered triple length types",len(types),flush=True)
for t in types:
    spare=247-(monotonic()-start)
    if spare<1:
        unresolved.append((t,'unstarted')); continue
    ans=test(t,min(5,spare))
    stats[ans[0]]+=1
    if ans[0]=='UNSAT':
        blockers+=ans[2]; steps+=ans[3]
    else: unresolved.append((t,ans))
    print("triple",t,ans,flush=True)
print("totals",dict(stats),"additional factor blockers",blockers,"RUP checks",steps,
      "unresolved",unresolved,"elapsed",round(monotonic()-start,1),flush=True)
```
