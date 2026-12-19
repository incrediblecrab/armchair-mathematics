```python
from itertools import combinations, product
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def paths(A):
    def go(p,used,blocked):
        if len(p)==6:
            if p[0]<p[-1]:yield p
            return
        v=p[-1]
        for w in bits(A[v]&~(used|blocked)):
            yield from go(p+(w,),used|1<<w,blocked|A[v])
    for v in range(len(A)):yield from go((v,),1<<v,0)

def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)

def exact(A,k,allowed=None):
    n=len(A)
    V=list(range(n)) if allowed is None else list(allowed)
    cl=[a|1<<v for v,a in enumerate(A)]
    D=np.array(cl,dtype=np.uint64)
    l=len(V)
    W=np.full((l,)*k,(1<<n)-1,dtype=np.uint64)
    mesh=np.indices(W.shape);keep=np.ones(W.shape,dtype=bool)
    moves=[[j for j,v in enumerate(V) if cl[u]>>v&1] for u in V]
    for i in range(k):
        shp=[1]*k;shp[i]=l; W &= ~D[V].reshape(shp)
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
            T=np.empty_like(P)
            for i,ns in enumerate(moves):
                sl=[slice(None)]*k;sl[axis]=i
                T[tuple(sl)]=np.bitwise_and.reduce(np.take(P,ns,axis=axis),axis=axis)
            P=T
        T=W&P
        if np.array_equal(T,W):return hist
        W=T

labels=list(combinations(range(5),2))
P=tuple(sum(1<<j for j,y in enumerate(labels) if not set(x)&set(y)) for x in labels)
a=labels.index((0,1));b=labels.index((2,3))
u=labels.index((0,2));v=labels.index((1,3))
pi=list(range(10))+[u,v]
A=tuple(sum(1<<j for j,y in enumerate(pi) if P[x]>>y&1) for x in pi)
n=len(A);H=sum(1<<i for i in (u,v,10,11));B0=P[a]|1<<a
assert not any(paths(A)) and not (A[a]|A[b])&H
assert all((A[i]&H).bit_count()==2 for i in bits(H))

def fit(dimg,rimg,dc,minimal):
    # All d_i have one neighborhood mask on the base, as do all r_i.
    # Variables 1..n are d-base, n+1..2n r-base. Matching d_i-r_i
    # and the r-clique are fixed. Every new edge must respect a retraction
    # onto the original Petersen graph, where passing is allowed.
    clauses=[[a+1]]
    for i,x in enumerate(pi):
        if not (P[dimg]|1<<dimg)>>x&1:clauses.append([-1-i])
        if (H|B0)>>i&1 or not (P[rimg]|1<<rimg)>>x&1:clauses.append([-1-i-n])
    if minimal:
        for j in bits(P[a]):
            cand=[i for i in range(n) if not B0>>i&1 and A[i]&B0==1<<j]
            clauses.append([-1-i for i in cand])
    def graph(t,dm,rm):
        X=A
        for j in range(t):
            X=add(X,dm|((((1<<j)-1)<<n) if dc else 0))
        for j in range(t):
            X=add(X,rm|1<<(n+j)|(((1<<j)-1)<<(n+t)))
        return X
    with Solver(name='cadical195',bootstrap_with=clauses) as sat:
        rounds=0
        while sat.solve():
            rounds+=1
            pos={x for x in sat.get_model() if x>0}
            dm=sum(1<<i for i in range(n) if i+1 in pos)
            rm=sum(1<<i for i in range(n) if i+1+n in pos)
            X=graph(6,dm,rm)
            bad=set()
            for p in paths(X):
                cl=set()
                for i,j in combinations(range(6),2):
                    s,t=sorted((p[i],p[j]))
                    if s<n<=t:
                        x=1+s+(n if t>=n+6 else 0)
                        cl.add(-x if j==i+1 else x)
                bad.add(tuple(sorted(cl)))
            if not bad:return dm,rm,graph(4,dm,rm),rounds
            for cl in bad:sat.add_clause(cl)
    return None

strong=None
for minimal in (False,True):
    hist=Counter();examples=[]
    for di in bits(P[a]|1<<a):
        for ri in bits(P[di]|1<<di):
            for dc in (0,1):
                ans=fit(di,ri,dc,minimal)
                hist[ans is not None]+=1
                if ans is None:continue
                dm,rm,X,rounds=ans
                rec=(minimal,-(dm&H).bit_count(),-rm.bit_count(),di,ri,dc,dm,rm)
                examples.append((di,ri,dc,dm,rm))
                if strong is None or rec>strong[0]:strong=(rec,X)
    print("require entire biclique inclusion-minimal",minimal,
          "Petersen-retract six-index templates SAT/UNSAT",dict(hist),
          "first feasible parameters",examples[:3],flush=True)

if strong:
    rec,X=strong
    B=B0|15<<n
    assert all(x&B for x in X) and not any(paths(X))
    restr=list(bits(B|H))
    cnt=0
    for U in combinations(range(len(X)),6):
        m=sum(1<<u for u in U)
        if sorted((X[u]&m).bit_count() for u in U)!=[1,1,2,2,2,2]:continue
        reach=1<<U[0]
        for _ in range(5):
            for i in list(bits(reach)):reach|=m&X[i]
        cnt+=reach==m
    print("base labels",labels,"duplicated labels",pi[10:],
          "best (minimal,-d-hole-hits,-r-base-degree,d-image,r-image,d-clique,d-mask,r-mask)",rec,
          "21-or-fewer vertex open masks",X,"biclique and hole",list(bits(B)),list(bits(H)),
          "induced P6 count by six-sets",cnt)
    print("unrestricted 2-cop fixed point",exact(X,2),
          "unrestricted 3-cop fixed point",exact(X,3),
          "three cops confined to biclique+hole",exact(X,3,restr),flush=True)
```
