```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Twelve full sites in a full hyperplane of rank 6: take six independent
# disjoint pairs and contract four. The four remaining full vertices contain
# two independent directions in the quotient plane. Test when a fifth edge
# can finish, first ignoring the in-plane coordinates of the ten extras.
V2=np.array(list(product(range(5),repeat=2)),dtype=np.int16)
T=list(combinations(range(4),2))
stats=Counter(); outstanding=[]
for fourth in V2:
    F=np.array([[0,0],[1,0],[0,1],fourth],dtype=np.int16)
    C=np.array([v for v in product(range(5),repeat=4)
                if any(np.any(F[i]!=F[j]) and v[i]+v[j]==4 for i,j in T)],dtype=np.int16)
    hits={}
    for l in range(4,15):
        q=(C[C.sum(axis=1)==l]@F)%5
        hits[l]=set((q@np.array([5,1])).tolist())
    for caps in ((3,3,3,1),(3,3,2,2)):
        D=np.array(list(product(*(range(c+1) for c in caps))),dtype=np.int16)
        n=D.sum(axis=1)
        for t in product(range(5),repeat=4):
            keep=(D@t)%5==0
            if any(len(hits[14-k])==25 for k in set(n[keep])):
                stats[caps,'scalar certificate']+=1
                continue
            outstanding.append((fourth.tolist(),caps,t))
print("Rank-six twelve-full planar core: scalar certificates",dict(stats),
      "cuts needing planar offsets",len(outstanding),"examples",outstanding[:3],flush=True)

# Rank-seven simplex: only six Gale orbits with <4 private vertices have
# at least five extra quadrics. Test the original union-of-matchings hole
# cardinality on every five-flat for these six. Other >=5-deficiency orbits
# have four private vertices and were covered by the six-label test (or
# by the twelve-full tetrahedron test for profiles with >=12 full sites).
parents=[
 (1,1,4,4,5,5,5,5,10,20),
 (1,1,1,1,4,4,5,5,24,24),
 (1,1,5,5,18,18,18,18,18,18),
 (1,1,5,5,5,5,5,19,19,20),
 (1,1,4,4,5,5,5,20,20,20),
 (0,0,1,1,4,4,5,5,20,20)]
def match(t):
    if not t: yield ()
    else:
        for i in range(1,len(t)):
            for q in match(t[1:i]+t[i+1:]):yield ((t[0],t[i]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)
iv=np.array([0,1,3,2,4],dtype=np.int16)
V=np.array(list(product(range(5),repeat=7)),dtype=np.int16)
w=5**np.arange(6,-1,-1,dtype=np.int32)
can=((V*iv[V[np.arange(len(V)),np.argmax(V!=0,axis=1)],None])%5)@w
dirs=np.flatnonzero(can==np.arange(len(V)))[1:]
Q=V[dirs]; qi=np.full(len(V),-1,dtype=np.int32);qi[dirs]=np.arange(len(Q))
proj5=np.array([v for v in product(range(5),repeat=5)
                if any(v) and next(t for t in v if t)==1],dtype=np.int16)
def heavy(W,lim):
    a=np.zeros((len(V),5),dtype=np.int32);a[W,0]=1;a=a.reshape((5,)*8)
    for k in range(7):
        a=np.moveaxis(a,k,0); b=np.empty_like(a)
        for t in range(5): b[t]=sum(np.roll(a[i],t*i,axis=-1) for i in range(5))
        a=np.moveaxis(b,0,k)
    h=a.reshape(-1,5)[dirs,0]
    order=np.argsort(-h,kind='stable')
    rank=np.empty(len(Q),dtype=np.int32);rank[order]=np.arange(len(Q))
    hs=h[order]; cutoff=len(W)+5*lim
    for i in range(len(order)-1):
        a=int(hs[i])
        if 6*a<cutoff:break
        end=np.searchsorted(-hs,-((cutoff-a+4)//5),side='right')
        js=order[i+1:end]
        for k in range(0,len(js),1024):
            j=js[k:k+1024]
            u=Q[order[i]]+np.arange(1,5,dtype=np.int16)[:,None,None]*Q[j]
            z=qi[can[(u%5)@w]]
            ok=(rank[z]>rank[j]).all(axis=0)
            s=a+h[j[ok]]+h[z[:,ok]].sum(axis=0)-len(W)
            assert not (s%5).any()
            for v,n in zip(j[ok][s>=5*lim],s[s>=5*lim]//5):
                yield Q[order[i]],Q[v],int(n)
for g in parents:
    G=V2[list(g)]
    i,j=next((i,j) for i,j in combinations(range(1,10),2)
             if (int(G[i,0])*int(G[j,1])-int(G[i,1])*int(G[j,0]))%5)
    free=[t for t in range(1,10) if t not in (i,j)]
    G=G[[0]+free+[i,j]]
    a,b=map(int,G[-2]);c,d=map(int,G[-1])
    F=np.vstack((np.zeros((1,7),dtype=np.int16),np.eye(7,dtype=np.int16),
                 (-iv[(a*d-b*c)%5]*np.array([[d,-c],[-b,a]])@G[1:8].T)%5))
    assert not (G.T@F%5).any()
    rel=V2[1:]@G.T%5
    ok=~((rel[:,M[:,:,0]]+rel[:,M[:,:,1]])%5==0).all(axis=2).any(axis=0)
    E=(F[M[ok,:,0]]-F[M[ok,:,1]])%5
    hit=np.zeros(len(V),dtype=bool)
    for k in range(0,len(E),80):
        q=((proj5@E[k:k+80])%5)@w
        hit[can[q]]=True
    hit[0]=True
    center=(-2*F.sum(axis=0))%5
    W=((V[~hit[can]]+center)%5)@w
    H=Counter(n for l,m,n in heavy(W,506))
    print("Gale parent",g,"total matching holes",len(W),
          "five-flat intersections of size >=506",sorted(H.items()),flush=True)
```
