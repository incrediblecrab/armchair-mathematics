```python
from itertools import combinations, product
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

pairs=list(combinations(range(4),2))
keys=[(0,45),(0,47),(0,63),(1,47),(1,63),(3,63),(5,45),(5,47),(5,63)]

def paths(A):
    def go(p,used,blocked):
        if len(p)==6:
            if p[0]<p[-1]: yield p
            return
        v=p[-1]
        for w in bits(A[v]&~(used|blocked)):
            yield from go(p+(w,),used|1<<w,blocked|A[v])
    for v in range(len(A)): yield from go((v,),1<<v,0)

def model(key,ds,es,seconds):
    S,E=key
    side=[0,1]+[(S>>i)&1 for i in range(4)]+[ds,es]
    need=[4+i for i,t in enumerate(side[:6]) if side.count(t)>1]
    # The two extra vertices d,e are in the dominating biclique. Their
    # private neighbors r,s are adjacent, and both miss the original core.
    # Unlike a pendant tail, every vertex of this realization is dominated.
    n=14+len(need)
    ix={ij:k+1 for k,ij in enumerate(combinations(range(n),2))}
    def edge(i,j):return ix[min(i,j),max(i,j)]
    fixed={}
    def fix(i,j,b):
        x=edge(i,j)
        assert x not in fixed or fixed[x]==bool(b)
        fixed[x]=bool(b)
    for i,j in pairs:fix(i,j,(j-i)%4 in (1,3))
    for i in range(4):
        for j in range(4,10):fix(i,j,j==6+i)
    for i,j in combinations(range(4,12),2):
        if side[i-4]!=side[j-4]:fix(i,j,1)
        if j<10:
            b=i<6 or (E>>pairs.index((i-6,j-6))&1)
            fix(i,j,b)
    for v in (12,13):
        for j in range(12):fix(v,j,j==v-2)
    fix(12,13,1)
    for j,u in enumerate(need,14):
        for i in range(4,12):fix(i,j,i==u)
    f=(1<<n)-1
    aux=len(ix)
    added=set()
    rounds=0
    start=time.monotonic()
    with Solver(name='cadical195',bootstrap_with=[[x if b else -x] for x,b in fixed.items()]) as sat:
        while time.monotonic()-start<seconds:
            if not sat.solve():return 'UNSAT',rounds,None
            pos={x for x in sat.get_model() if x>0}
            A=[0]*n
            for (i,j),x in ix.items():
                if x in pos:A[i]|=1<<j; A[j]|=1<<i
            rounds+=1
            dirty=False
            for p in paths(A):
                cl=[-edge(p[i],p[j]) if j==i+1 else edge(p[i],p[j])
                    for i,j in combinations(range(6),2)]
                cl=tuple(sorted(x for x in cl if abs(x) not in fixed))
                assert cl
                if cl not in added:added.add(cl);sat.add_clause(cl)
                dirty=True
            N=[a|1<<i for i,a in enumerate(A)]
            for c in combinations(range(n),3):
                if N[c[0]]|N[c[1]]|N[c[2]]!=f:continue
                dirty=True
                ws=[]
                for v in range(n):
                    if v in c:continue
                    esv=[edge(v,j) for j in c]
                    if any(fixed.get(x) is True for x in esv):continue
                    aux+=1;ws.append(aux)
                    for x in esv:
                        if x not in fixed:sat.add_clause([-aux,-x])
                sat.add_clause(ws)
            if not dirty:
                assert all(any(A[v]>>b&1 for b in range(4,12)) for v in range(n))
                return 'SAT',rounds,tuple(A)
    return 'budget',rounds,None

def exact(A,k):
    n=len(A); f=(1<<n)-1
    D=np.array([a|1<<i for i,a in enumerate(A)],dtype=np.uint64)
    dims=(n,)*k
    W=np.full(dims,f,dtype=np.uint64)
    for axis in range(k):
        shp=[1]*k;shp[axis]=n
        W &= ~D.reshape(shp)
    mesh=np.indices(dims)
    take=np.ones(dims,dtype=bool)
    for i in range(k-1):take &= mesh[i]<=mesh[i+1]
    hist=[]
    while True:
        counts=Counter(map(int,W[take]))
        hist.append((sum(x.bit_count()*a for x,a in counts.items()),counts[0]))
        pre=W.copy()
        for i in range(n):
            np.bitwise_or(pre,np.where((W>>np.uint64(i))&np.uint64(1),D[i],np.uint64(0)),out=pre)
        for axis in range(k):
            V=np.empty_like(pre)
            for i in range(n):
                sl=[slice(None)]*k;sl[axis]=i
                V[tuple(sl)]=np.bitwise_and.reduce(np.take(pre,list(bits(int(D[i]))),axis=axis),axis=axis)
            pre=V
        V=pre&W
        if np.array_equal(V,W):return hist
        W=V

def chordal_remainders(A):
    import networkx as nx
    G=nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    N=[a|1<<v for v,a in enumerate(A)]
    return sum(nx.is_chordal(G.subgraph(list(bits(((1<<len(A))-1)&~(N[i]|N[j])))))
               if N[i]|N[j]!=(1<<len(A))-1 else True
               for i,j in combinations(range(len(A)),2))

best=None
tot=Counter()
for key in keys:
    row=[]
    for ds,es in ((0,0),(0,1),(1,1)):  # d,e and r,s may be interchanged
        status,rounds,A=model(key,ds,es,4)
        tot[status]+=1
        if A is None:row.append((ds,es,status,rounds));continue
        two=exact(A,2)
        cp=chordal_remainders(A)
        score=(not bool(two[-1][1]),-cp,len(two))
        row.append((ds,es,status,rounds,two[-1],cp))
        if best is None or score>best[0]:best=(score,key,ds,es,A,two)
    print("C4 singleton cover",key,"(d-side,e-side,status,rounds[,two-cop fixed point,chordal-remainder pairs]):",row,flush=True)
print("totals",dict(tot))
if best:
    _,key,ds,es,A,two=best
    # Independent induced-P6 check by all 6-sets: degree pattern plus
    # connectivity is necessary and sufficient.
    count=0
    for U in combinations(range(len(A)),6):
        m=sum(1<<i for i in U)
        if sorted((A[i]&m).bit_count() for i in U)!=[1,1,2,2,2,2]:continue
        seen=1<<U[0]
        for _ in range(5):
            for i in list(bits(seen)):seen|=m&A[i]
        count+=seen==m
    print("strongest realized seed",key,ds,es,"open adjacency masks",A,
          "P6 count",count,"two-cop horizons",two,"three-cop horizons",exact(A,3),flush=True)
```
