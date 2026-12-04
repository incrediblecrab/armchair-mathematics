```python
from itertools import combinations, product
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return tuple(x | ((m>>i&1)<<len(A)) for i,x in enumerate(A))+(m,)

def paths(A):
    def go(p,used,blocked):
        if len(p)==6:
            if p[0]<p[-1]: yield p
            return
        v=p[-1]
        for w in bits(A[v]&~(used|blocked)):
            yield from go(p+(w,),used|1<<w,blocked|A[v])
    for v in range(len(A)): yield from go((v,),1<<v,0)

def make(h,c,ass,ee):
    A=add(add(tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h)),0),1<<h)
    op=[(i,j) for i,j in combinations(range(len(c)),2) if ass[i][0]==ass[j][0]]
    for j,(s,e) in enumerate(ass):
        m=c[j]|((1<<(1-s)|e<<s)<<h)
        A=add(A,m|sum(1<<(h+2+i) for i in range(j)
                      if ass[i][0]!=s or ee>>op.index((i,j))&1))
    return A,(0,1)+tuple(s for s,e in ass)

def generate(h,c,ass,ee,ds,dc):
    A,side=make(h,c,ass,ee)
    n=len(A)
    if next(paths(A),None) is not None: return
    q=len(c); hole=(1<<h)-1
    assert min(len(t) for k in range(1,q+1) for t in combinations(c,k)
               if np.bitwise_or.reduce(t)==hole)==q
    baseB=((1<<n)-1)^hole
    # Search a matched pair d_0,d_1 and r_0,r_1. The d's are on
    # the same biclique side, with identical neighborhoods in the core.
    # The r's miss the core, see just their own d, and are adjacent.
    # Once four copies work, these robber positions beat every strategy
    # whose cop destinations are confined to the hole and the FULL biclique.
    needed=[h+i for i,s in enumerate(side) if side.count(s)+(2 if s==ds else 0)>1]
    N=n+4+len(needed)
    nd=n; nr=n+2; nw=n+4
    ij={p:k for k,p in enumerate(combinations(range(N),2),1)}
    def edge(i,j):return ij[min(i,j),max(i,j)]
    fixed={}; clauses=[]
    def fix(i,j,b):
        x=edge(i,j)
        assert x not in fixed or fixed[x]==bool(b)
        fixed[x]=bool(b)
    for i,j in combinations(range(n),2):fix(i,j,A[i]>>j&1)
    for v in range(n):
        x,y=edge(v,nd),edge(v,nd+1)
        clauses.extend(([-x,y],[x,-y]))
        for i in range(2):
            fix(v,nr+i,0)
            if v>=h and side[v-h]!=ds:fix(v,nd+i,1)
    fix(nd,nd+1,dc);fix(nr,nr+1,1)
    for i,j in product(range(2),repeat=2):fix(nd+i,nr+j,i==j)
    for i,u in enumerate(needed,nw):
        for v in range(h,n+2):fix(i,v,u==v)
        x,y=edge(i,nr),edge(i,nr+1)
        clauses.extend(([-x,y],[x,-y]))
    for sub in combinations(c,q-2):
        hit=0
        for m in sub:hit|=m
        clauses.append([-edge(i,nd) for i in bits(hole^hit)])
    for x,b in fixed.items():clauses.append([x if b else -x])
    with Solver(name='cadical195',bootstrap_with=clauses) as sat:
        while sat.solve():
            pos={x for x in sat.get_model() if x>0}
            X=[0]*N
            for (i,j),x in ij.items():
                if x in pos:X[i]|=1<<j;X[j]|=1<<i
            bad=set()
            for p in paths(X):
                cl=[]
                for i,j in combinations(range(6),2):
                    x=edge(p[i],p[j])
                    if x not in fixed:cl.append(-x if j==i+1 else x)
                bad.add(tuple(sorted(cl)))
            if bad:
                for cl in bad:sat.add_clause(cl)
                continue
            def pump(t):
                Y=A
                for j in range(t):
                    Y=add(Y,(X[nd]&((1<<n)-1))|((((1<<j)-1)<<n) if dc else 0))
                for j in range(t):
                    Y=add(Y,1<<(n+j)|(((1<<j)-1)<<(n+t)))
                for j in range(len(needed)):
                    w=X[nw+j]
                    wm=(w&((1<<n)-1))|((w>>nw) & ((1<<j)-1))<<(n+2*t)
                    if w>>nr&1:wm|=((1<<t)-1)<<(n+t)
                    Y=add(Y,wm)
                return Y
            Y=pump(6)
            # Every induced P6 uses at most 6 distinct matched indices.
            # If a new obstruction uses more than 2 indices, project its
            # 15 edge decisions to the SAT variables, using pair symmetry.
            p=next(paths(Y),None)
            if p is not None:
                def representative(i,j):
                    def label(v):
                        if v<n:return 0,v
                        if v<n+6:return 1,v-n
                        if v<n+12:return 2,v-(n+6)
                        return 0,nw+v-(n+12)
                    a,i=label(i);b,j=label(j)
                    roots=(0,nd,nr)
                    if a==0 and b==0:return edge(i,j)
                    if a==0:return edge(i,roots[b])
                    if b==0:return edge(roots[a],j)
                    return edge(roots[a],roots[b]+int(i!=j))
                cl=set()
                for i,j in combinations(range(6),2):
                    x=representative(p[i],p[j])
                    if x not in fixed:cl.add(-x if j==i+1 else x)
                sat.add_clause(list(cl))
                continue
            yield pump(4),n,needed
            return

def exact(A,k,allowed=None):
    n=len(A);full=(1<<n)-1
    allowed=list(range(n)) if allowed is None else list(allowed)
    D=np.array([a|1<<i for i,a in enumerate(A)],dtype=np.uint64)
    l=len(allowed);W=np.full((l,)*k,full,dtype=np.uint64)
    mesh=np.indices(W.shape);keep=np.ones(W.shape,dtype=bool)
    moves=[[j for j,v in enumerate(allowed) if int(D[u])>>v&1] for u in allowed]
    for i in range(k):
        shp=[1]*k;shp[i]=l; W &= ~D[allowed].reshape(shp)
        if i:keep &= mesh[i-1]<=mesh[i]
    hist=[]
    while True:
        counts=Counter(map(int,W[keep]))
        hist.append((sum(x.bit_count()*a for x,a in counts.items()),counts[0],
                     min(x.bit_count() for x in counts)))
        P=np.zeros_like(W)
        for i in range(n):
            P|=np.where((W>>np.uint64(i))&np.uint64(1),D[i],np.uint64(0))
        for axis in range(k):
            V=np.empty_like(P)
            for i,ns in enumerate(moves):
                sl=[slice(None)]*k;sl[axis]=i
                V[tuple(sl)]=np.bitwise_and.reduce(np.take(P,ns,axis=axis),axis=axis)
            P=V
        V=W&P
        if np.array_equal(V,W):return hist
        W=V

cases=[
 (4,(1,6,10),((0,1),(0,1),(0,0)),1),
 (4,(1,2,12),((0,1),(1,1),(0,1)),1),
 (5,(5,11,25),((0,1),(0,0),(1,1)),1),
 (5,(5,11,19),((0,1),(0,0),(0,1)),6),
 (6,(9,23,39),((0,1),(1,0),(1,1)),1),
 (6,(11,21,51),((0,1),(0,0),(0,1)),7),
 (4,(1,14),((0,1),(0,1)),1),
 (5,(15,27),((0,1),(0,1)),1),
 (6,(23,47),((0,1),(1,0)),0)]
best=None
for h,c,ass,ee in cases:
    outcomes=[]
    for ds,dc in product((0,1),repeat=2):
        row=next(generate(h,c,ass,ee,ds,dc),None)
        outcomes.append(row is not None)
        if row is None:continue
        X,n,need=row
        B=sum(1<<v for v in range(h,n+4))
        assert not any(paths(X)) and all((a&B) for a in X)
        assert all(any((X[v]&B)==1<<b for v in range(len(X)) if not (B>>v&1))
                   for b in list(need)+list(range(n,n+4)))
        two=exact(X,2)
        score=(len(c),two[-1][1]==0,-two[0][1],-len(X))
        if best is None or score>best[0]:best=(score,h,c,ass,ee,ds,dc,X,n,two)
    print("C",h,"cover",c,"core",ass,ee,"six-index pump feasible for (side,d-clique) 00,01,10,11:",outcomes,flush=True)
if best:
    _,h,c,ass,ee,ds,dc,X,n,two=best
    allowed=range(n+4)
    print("finite four-index example",h,c,ass,ee,ds,dc,"order",len(X),
          "open adjacency masks",X,"matched d indices",list(range(n,n+4)),
          "matched robber clique",list(range(n+4,n+8)))
    print("induced P6 count",sum(1 for _ in paths(X)),
          "restricted three cops",exact(X,3,allowed),
          "unrestricted two cops",two,"unrestricted three cops",exact(X,3),flush=True)
```
