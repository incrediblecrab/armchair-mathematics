```python
from itertools import combinations, permutations
from collections import Counter
from functools import reduce
from operator import or_
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x^=b

def run(drop,budget):
    start=monotonic()
    P=[p for p in combinations(range(6),2)
       if not drop or p not in ((0,1),(2,3),(4,5))]
    n=len(P)
    f=(1<<n)-1
    g=[sum(1<<j for j,y in enumerate(P) if not set(x).intersection(y)) for x in P]
    N=[t|1<<i for i,t in enumerate(g)]
    pieces=[[(0,0,0)]]+[[] for _ in range(5)]
    def dfs(x,used,blocked,root,av,k):
        pieces[k].append((used,blocked,root))
        if k<5:
            for y in bits(av&g[x]):
                dfs(y,used|1<<y,blocked|N[y],root,av&~N[x],k+1)
    for x in range(n):
        dfs(x,1<<x,N[x],1<<x,f^(1<<x),1)
    def forests(total,k):
        for u,b,r in pieces[k]:
            for v,_,s in pieces[total-k]:
                if not b&v:
                    yield u|v,r,s
    T=np.arange(f+1,dtype=np.int32)
    keep=np.ones(f+1,dtype=bool)
    for u,r in {(u,r|s) for k in range(3) for u,r,s in forests(5,k)}:
        keep &= (T&u)!=r
    def point_or_trace(m):
        X=np.tile(np.array([f^v for v in N],dtype=np.int32),(len(m),1))
        while True:
            R=np.zeros_like(X)
            for i,h in enumerate(N):
                z=X&h
                R |= (((z&(z-1))!=0)&((z&~m[:,None])!=0)).astype(np.int32)<<i
            Y=X.copy()
            for i,h in enumerate(N):
                Y[:,i]&=np.bitwise_and.reduce(R[:,list(bits(h))],axis=1)
            if np.array_equal(X,Y):
                return np.any(X!=0,axis=1)
            X=Y
    live=np.concatenate([point_or_trace(a) for a in np.array_split(T,max(1,len(T)//2048))])
    S=list(map(int,T[keep & live & (T!=0)]))
    ix={t:i for i,t in enumerate(S)}
    m=len(S)
    two={p for k in range(5) for p in forests(4,k)}
    comp=[]
    V=np.array(S,dtype=np.int32)
    for t in S:
        ok=live[V|t].copy()
        for u,r,s in two:
            if t&u==r:
                ok &= (V&u)!=s
        comp.append(sum(1<<int(i) for i in np.flatnonzero(ok)))
    group=[]
    for p in permutations(range(6)):
        image=[tuple(sorted((p[x],p[y]))) for x,y in P]
        if set(image)==set(P):
            pm=[1<<P.index(z) for z in image]
            group.append([ix[sum(pm[i] for i in bits(t))] for t in S])
    orbit={}
    roots=[]
    for i,mask in enumerate(comp):
        for j in bits(mask):
            if (i,j) not in orbit:
                k=len(roots)
                roots.append((i,j))
                for p in group:
                    orbit[p[i],p[j]]=orbit[p[j],p[i]]=k
    cover=[sum(1<<i for i,t in enumerate(S) if t>>v&1) for v in range(n)]
    def minimal(side,other):
        return len(side)==1 or all(reduce(or_,(S[j] for j in side+other
            if False),0)==0 and
            S[i]&~(reduce(or_,(S[j] for j in side if j!=i),0) |
                   reduce(or_,(S[j] for j in other),0)) for i in side)

    def complete(a,b):
        aa=[S[i] for i in a]
        bb=[S[i] for i in b]
        A=list(range(n,n+len(a)))
        B=list(range(n+len(a),n+len(a)+len(b)))
        h=g[:]+aa+bb
        for d in A+B:
            for x in bits(h[d]):
                h[x]|=1<<d
        for x in A:
            for y in B:
                h[x]|=1<<y
                h[y]|=1<<x
        edges=list(combinations(A,2))+list(combinations(B,2))
        idx={e:i+1 for i,e in enumerate(edges)}
        full=(1<<len(h))-1
        def path(G):
            def extend(p,av):
                v=p[-1]
                nex=G[v]&av
                if len(p)==5:
                    if nex:
                        return p+((nex&-nex).bit_length()-1,)
                else:
                    for w in bits(nex):
                        pp=extend(p+(w,),av&~G[v])
                        if pp is not None:
                            return pp
            for v in range(len(G)):
                pp=extend((v,),full^(1<<v))
                if pp is not None:
                    return pp
        with Solver(name='g3') as sol:
            for i in idx.values():
                sol.add_clause([i,-i])
            while sol.solve():
                on={i for i in sol.get_model() if i>0}
                G=h[:]
                for i in on:
                    u,v=edges[i-1]
                    G[u]|=1<<v
                    G[v]|=1<<u
                p=path(G)
                if p is None:
                    return tuple(sorted(on))
                sol.add_clause([(-idx[e] if idx[e] in on else idx[e])
                                for e in combinations(sorted(p),2) if e in idx])
        return None

    stats=Counter()
    examples=[]
    seen_covers=set()
    class Timeout(Exception): pass
    print("bank",drop,"nonblank traces",m,"cross-pair orbits",len(roots),
          "trace degree histogram",sorted(Counter(t.bit_count() for t in comp).items()),flush=True)
    try:
        for k,(i,j) in enumerate(roots):
            compat=[sum(1<<v for v in bits(mask) if orbit[u,v]>=k)
                    for u,mask in enumerate(comp)]
            visited=set()
            def visit(a,b,ca,cb,uncovered):
                if (a,b) in visited:
                    return
                visited.add((a,b))
                if monotonic()-start>budget:
                    raise Timeout
                left=tuple(bits(a))
                right=tuple(bits(b))
                if not minimal(left,right) or not minimal(right,left):
                    return
                if uncovered:
                    v=min(bits(uncovered),key=lambda x:((ca&cover[x]).bit_count()+
                                                        (cb&cover[x]).bit_count()))
                    for u in bits(ca&cover[v]):
                        visit(a|1<<u,b,ca&~(1<<u),cb&compat[u],uncovered&~S[u])
                    for u in bits(cb&cover[v]):
                        visit(a,b|1<<u,ca&compat[u],cb&~(1<<u),uncovered&~S[u])
                    return
                if (left,right) in seen_covers:
                    return
                for p in group:
                    l=tuple(sorted(p[u] for u in left))
                    r=tuple(sorted(p[u] for u in right))
                    seen_covers.update(((l,r),(r,l)))
                result=complete(left,right)
                stats[len(left)+len(right),result is not None]+=1
                if result is not None and len(examples)<8:
                    examples.append(([S[u] for u in left],[S[u] for u in right],result))
            visit(1<<i,1<<j,compat[j]&~(1<<i),compat[i]&~(1<<j),f&~(S[i]|S[j]))
        status="exhausted"
    except Timeout:
        status=f"partial at root {k}/{len(roots)}"
    print("status",status,"minimal cover orbits by (size,P6-free completable)",
          sorted(stats.items()),"labelled covers visited up to symmetry",len(seen_covers),
          "first feasible (A,B,one-based present intraedge indices)",examples,flush=True)

run(True,100)
run(False,165)
```
