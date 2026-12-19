```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u

def seed(q,L):
    A=[1<<((i-1)%6)|1<<((i+1)%6) for i in range(6)]
    for z in (51,q,*L):
        for j in bits(z): A[j]|=1<<len(A)
        A.append(z)
    return A

def expand(A,replacements):
    n=len(A)
    classes=[[i] for i in range(n)]
    for i,(size,edges) in replacements.items():
        classes[i]+=list(range(n,n+size-1))
        n+=size-1
    B=[0]*n
    def edge(u,v):
        B[u]|=1<<v; B[v]|=1<<u
    for i,g in enumerate(classes):
        for j in bits(A[i]&((1<<i)-1)):
            for u in g:
                for v in classes[j]: edge(u,v)
        if i in replacements:
            for a,b in replacements[i][1]: edge(g[a],g[b])
    return B,classes

def path6(A):
    def dfs(u,avail,k):
        if not k: return True
        return any(dfs(j,avail&~(A[u]|1<<j),k-1) for j in bits(A[u]&avail))
    return any(dfs(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))

def split(A,v,x,y,r):
    U=((1<<len(A))-1)&~(1<<v|A[v]); H=1<<r
    assert H&U
    while True:
        t=H
        for i in bits(H): t|=A[i]&U
        if t==H: return ((H&A[x]&~A[y]).bit_count(),(H&A[y]&~A[x]).bit_count())
        H=t

def game(A,k,watch=()):
    n=len(A); U=(1<<n)-1
    N=np.array([a|1<<i for i,a in enumerate(A)],dtype=np.uint32)
    W=np.full((n,)*k,U,dtype=np.uint32)
    for axis in range(k):
        sh=[1]*k; sh[axis]=n; W&=~N.reshape(sh)
    ix=tuple(np.array(u) for u in zip(*combinations_with_replacement(range(n),k)))
    closed=[list(bits(int(a))) for a in N]; hist=[]; wh=[]
    while True:
        hist.append(int(np.count_nonzero(W[ix])))
        wh.append(tuple(bool(int(W[c])>>r&1) for c,r in watch))
        P=np.zeros_like(W)
        for i in range(n): P|=np.where((W>>i)&1,N[i],np.uint32(0))
        for axis in range(k):
            Q=np.moveaxis(P,axis,0)
            P=np.moveaxis(np.stack([np.bitwise_and.reduce(Q[g],axis=0) for g in closed]),0,axis)
        W2=W&P
        if np.array_equal(W2,W): return hist,wh
        W=W2

seeds=[(seed(45,(118,)),4,8),(seed(45,(104,374)),8,9),
       (seed(45,(120,374)),8,9),(seed(57,(124,374)),8,9)]
atlas=nx.graph_atlas_g()
small={n:[(n,tuple(g.edges())) for g in atlas if len(g)==n] for n in (2,3,4,5)}
for a,b in ((5,2),(4,3)):
    counts=Counter()
    for A,S,T in seeds:
        for X in small[a]:
            for Y in small[b]:
                B,g=expand(A,{2:X,7:Y})
                assert split(B,6,1,0,3)==(a,b) and not path6(B)
                watch=[((6,0,1),3)]
                for p in g[2]: watch.extend([((0,1,p),4),((1,p,3),5)])
                for q in g[7]: watch.extend([((1,0,q),S),((0,q,3),T)])
                hist,wh=game(B,3,watch)
                assert all(wh[0]) and hist[-1]==0
                counts[(next(i for i,row in enumerate(wh) if not all(row)),
                        next(i for i,row in enumerate(wh) if not row[0]),
                        len(hist)-1)]+=1
    print("original split",a,b,"full-game (first joint deletion, root deletion, all rows empty):counts",
          sorted(counts.items()),flush=True)

# An explicit finite family keeping the original split fixed while increasing
# both rotated totals; count the actual components, not just mask differences.
A,S,T=seeds[0]
for m in (1,2,4,6):
    B,_=expand(A,{2:(4,()),7:(3,()),3:(m,()),4:(m,())})
    splits=[split(B,*z) for z in ((6,1,0,3),(1,0,2,4),(2,1,3,5))]
    assert not path6(B)
    outcomes=[]
    for k in (1,2,3):
        h,_=game(B,k); outcomes.append(h)
    print("independent copies |p|=4,|q|=3,|r|=|s|=",m,
          "order",len(B),"original/rotated splits",splits,
          "nonempty 1-,2-,3-cop initial rows to fixed point",outcomes,flush=True)
```
