```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import reduce
from operator import or_
import numpy as np
from pysat.solvers import Solver

def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x^=b

def path_search(g,k,first=False):
    def dfs(v,av,left):
        nxt=g[v]&av
        if left==1:
            if first:
                return (v,(nxt&-nxt).bit_length()-1) if nxt else ()
            return nxt.bit_count()
        t=0
        for w in bits(nxt):
            z=dfs(w,av&~g[v],left-1)
            if first:
                if z:
                    return (v,)+z
            else:
                t+=z
        return () if first else t
    f=(1<<len(g))-1
    t=0
    for v in range(len(g)):
        z=dfs(v,f^(1<<v),k-1)
        if first:
            if z:
                return z
        else:
            t+=z
    return () if first else t//2

def graph_masks(g,a,b):
    q=len(g)
    h=g[:]+list(a)+list(b)
    A=tuple(range(q,q+len(a)))
    B=tuple(range(q+len(a),len(h)))
    for d in A+B:
        for i in bits(h[d]):
            h[i]|=1<<d
    for i in A:
        for j in B:
            h[i]|=1<<j
            h[j]|=1<<i
    E=list(combinations(A,2))+list(combinations(B,2))
    var={e:i+1 for i,e in enumerate(E)}
    with Solver(name='g3') as sol:
        for v in var.values():
            sol.add_clause([v,-v])
        while sol.solve():
            on={v for v in sol.get_model() if v>0}
            G=h[:]
            for v in on:
                i,j=E[v-1]
                G[i]|=1<<j
                G[j]|=1<<i
            p=path_search(G,6,True)
            if p:
                variables=[var[e] for e in combinations(sorted(p),2) if e in var]
            else:
                yield G,A,B,sum(1<<(v-1) for v in on)
                variables=list(var.values())
            sol.add_clause([-v if v in on else v for v in variables])

def game(g,k,A=(),B=(),q=None):
    n=len(g)
    full=np.uint32((1<<n)-1)
    H=np.array([v|1<<i for i,v in enumerate(g)],dtype=np.uint32)
    shape=(n,)*k
    def axis(t,i):
        return t.reshape((1,)*i+(n,)+(1,)*(k-1-i))
    X=np.full(shape,full if q is None else np.uint32((1<<q)-1))
    L=np.ones(shape,dtype=bool)
    for i in range(k):
        X &= ~axis(H,i)
    for side in (A,B):
        if side:
            present=np.zeros(shape,dtype=bool)
            s=np.array([v in side for v in range(n)])
            for i in range(k):
                present |= axis(s,i)
            L &= present
    X[~L]=0
    reps=tuple(np.array([c for c in combinations_with_replacement(range(n),k)
                         if L[c]],dtype=np.intp).T)
    hist=[]
    move=[list(bits(int(t))) for t in H]
    while True:
        t=X[reps]
        hist.append((sum(int(v).bit_count() for v in t),int(np.count_nonzero(t))))
        R=np.zeros_like(X)
        for i,h in enumerate(H):
            R |= np.where(X&h,np.uint32(1<<i),np.uint32(0))
        R[~L]=full
        for i in range(k):
            old=R.swapaxes(0,i)
            new=np.empty_like(old)
            for x,ix in enumerate(move):
                new[x]=np.bitwise_and.reduce(old[ix],axis=0)
            R=new.swapaxes(0,i)
        Y=X&R
        if np.array_equal(X,Y):
            return len(t),hist
        X=Y

def run(drop):
    P=[p for p in combinations(range(6),2)
       if not drop or p not in ((0,1),(2,3),(4,5))]
    n=len(P)
    g=[sum(1<<j for j,y in enumerate(P) if not set(x).intersection(y)) for x in P]
    f=(1<<n)-1
    N=[t|1<<i for i,t in enumerate(g)]
    pieces=[[(0,0,0)]]+[[] for _ in range(5)]
    def dfs(x,u,b,r,av,k):
        pieces[k].append((u,b,r))
        if k<5:
            for y in bits(av&g[x]):
                dfs(y,u|1<<y,b|N[y],r,av&~N[x],k+1)
    for i in range(n):
        dfs(i,1<<i,N[i],1<<i,f^(1<<i),1)
    def forests(total,k):
        for u,b,r in pieces[k]:
            for v,_,s in pieces[total-k]:
                if not b&v:
                    yield u|v,r,s
    T=np.arange(f+1,dtype=np.int32)
    keep=np.ones(len(T),dtype=bool)
    for u,r in {(u,r|s) for k in range(3) for u,r,s in forests(5,k)}:
        keep &= (T&u)!=r
    def live(m):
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
    liveU=np.concatenate([live(t) for t in np.array_split(T,max(1,len(T)//2048))])
    S=list(map(int,T[keep & liveU & (T!=0)]))
    ix={t:i for i,t in enumerate(S)}
    m=len(S)
    two={p for k in range(5) for p in forests(4,k)}
    V=np.array(S,dtype=np.int32)
    clauses=[]
    for i,t in enumerate(S):
        ok=liveU[t|V].copy()
        for u,r,s in two:
            if t&u==r:
                ok &= (V&u)!=s
        clauses.extend([-(1+i),-(1+m+int(j))] for j in np.flatnonzero(~ok))
    for x in range(n):
        clauses.append([1+i+o for i,t in enumerate(S) if t>>x&1 for o in (0,m)])
    clauses.extend([list(range(1,1+m)),list(range(1+m,1+2*m))])
    autos=[]
    for p in permutations(range(6)):
        image=[tuple(sorted((p[x],p[y]))) for x,y in P]
        if set(image)==set(P):
            pm=[1<<P.index(z) for z in image]
            autos.append([ix[sum(pm[i] for i in bits(t))] for t in S])
    census=Counter()
    games=Counter()
    histories=Counter()
    first={}
    with Solver(name='g3',bootstrap_with=clauses) as sol:
        while sol.solve():
            on={v for v in sol.get_model() if 1<=v<=2*m}
            for v in sorted(on,reverse=True):
                c=on-{v}
                if any(t<=m for t in c) and any(t>m for t in c) and \
                    reduce(or_,(S[(t-1)%m] for t in c),0)==f:
                    on=c
            a=tuple(sorted(t-1 for t in on if t<=m))
            b=tuple(sorted(t-1-m for t in on if t>m))
            orbit=set()
            for perm in autos:
                l=tuple(sorted(perm[i] for i in a))
                r=tuple(sorted(perm[i] for i in b))
                orbit.update(((l,r),(r,l)))
            for l,r in orbit:
                sol.add_clause([-1-i for i in l]+[-1-m-i for i in r])
            # Use canonical guard order for stable edge-mask reporting.
            a,b=min((tuple(S[i] for i in l),tuple(S[i] for i in r)) for l,r in orbit)
            feasible=0
            for G,A,B,mask in graph_masks(g,a,b):
                feasible+=1
                op,rh=game(G,3,A,B,n)
                tag='restricted cops'
                if rh[-1][1]==op:
                    assert path_search(G,6)==0
                    u,uh=game(G,3)
                    v,vh=game(G,2)
                    tag='unrestricted evasion' if uh[-1][1]==u else (
                        'c=3' if vh[-1][1]==v else 'c<=2')
                    private=all(t & ~reduce(or_,a[:i]+a[i+1:]+b,0)
                                for i,t in enumerate(a)) and all(
                        t & ~reduce(or_,b[:i]+b[i+1:]+a,0) for i,t in enumerate(b))
                    key=(tag,private)
                    if key not in first:
                        first[key]=(a,b,mask,len(G),path_search(G,5),op,rh,u,uh,v,vh)
                games[tag]+=1
                histories[tag,len(rh)-1]+=1
            census[len(a)+len(b),bool(feasible),'orbits']+=1
            census[len(a)+len(b),bool(feasible),'labelled']+=len(orbit)
    print("Q",n,"minimal both-nonblank covers",sorted(census.items()),
          "all feasible edge masks per canonical template, outcomes",dict(games),
          "restricted elimination depth",sorted(histories.items()),flush=True)
    print("first explicit per (outcome,all guard traces have a private vertex):",
          first,flush=True)

run(True)
run(False)
```
