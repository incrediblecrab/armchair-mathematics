```python
from itertools import combinations as cc, permutations, product
from functools import lru_cache
import numpy as np
import time

# Two cops occupy opposite shores. They can choose any opposite-shore pair
# on every move. The third follows one step behind the robber's last vertex.
# A surviving trace in this relaxation need not come from one finite graph.
def experiment(s,h,L=5):
    A,B=tuple(range(s)),tuple(range(s,4))
    internal=list(cc(A,2))+list(cc(B,2))
    E=set(product(A,B))|{e for i,e in enumerate(internal) if h>>i&1}
    anchors=[(1<<a)|(1<<b) for a,b in product(A,B)]
    masks=[m for m in range(1,16) if any(not m&a for a in anchors)]
    k=len(masks)
    start=time.monotonic()
    def edges(d):return list(cc(range(d),2))
    def sig(U,S):
        return sum(1<<i for i,(a,b) in enumerate(cc(U,2)) if (a,b) in S)
    pathgraphs=[]
    for p in permutations(range(6)):
        if p[0]<p[-1]:
            pathgraphs.append({tuple(sorted(e)) for e in zip(p,p[1:])})
    @lru_cache(None)
    def local(d,z):
        # Exclude P6s using all d specified exterior vertices.
        if d==6:return z not in path6
        tab=np.ones((k,)*d,dtype=bool)
        for Q in cc(range(4),6-d):
            b=len(Q)
            outside=tuple(range(b,6))
            for P in pathgraphs:
                if sig(outside,P)!=z or sig(tuple(range(b)),P)!=sig(Q,E):continue
                choices=[]
                for x in outside:
                    J=[i for i,m in enumerate(masks)
                       if all(bool(m&(1<<q))==((j,x) in P) for j,q in enumerate(Q))]
                    if not J:break
                    choices.append(J)
                else:tab[np.ix_(*choices)]=False
        return tab
    path6={sig(tuple(range(6)),P) for P in pathgraphs}
    def shapes(d):
        more=[(a,b) for a,b in edges(d) if b-a>=3]
        for j in range(1<<len(more)):
            yield {(a,a+1) for a in range(d-1)}|{e for i,e in enumerate(more) if j>>i&1}
    def valid(d,S):
        ans=np.ones((k,)*d,dtype=bool)
        for cnt in range(2,min(6,d)+1):
            for U in cc(range(d),cnt):
                val=local(cnt,sig(U,S))
                if cnt==6:
                    if not val:
                        ans.fill(False)
                        return ans
                else:
                    ans&=val.reshape(tuple(k if j in U else 1 for j in range(d)))
        return ans
    shapesL=list(shapes(L))
    init={sig(tuple(range(L)),S):valid(L,S) for S in shapesL}
    trans=[]
    for S in shapes(L+1):
        a=sig(tuple(range(L)),S)
        b=sig(tuple(range(1,L+1)),S)
        tab=valid(L+1,S)
        if tab.any():trans.append((a,b,tab))
    filters=[sum(1<<j for j,m in enumerate(masks) if not m&q) for q in anchors]
    # Summarize the set of possible appended masks by a byte per prefix.
    assert k<=8
    packed=[(a,b,np.packbits(t,axis=-1,bitorder="little")[...,0]) for a,b,t in trans]
    del trans
    enough=np.array([all(z&f for f in filters) for z in range(256)],dtype=bool)
    bymask=np.array([1<<j for j in range(k)],dtype=np.uint8)
    T=init
    counts=[]
    while True:
        counts.append(sum(int(t.sum()) for t in T.values()))
        suffix={b:np.bitwise_or.reduce(t*bymask,axis=-1) for b,t in T.items()}
        replies={a:np.zeros_like(t,dtype=np.uint8) for a,t in T.items()}
        for a,b,t in packed:replies[a]|=t & suffix[b][None,...]
        U={a:t & enough[replies[a]] for a,t in T.items()}
        if all(np.array_equal(U[a],t) for a,t in T.items()):break
        T=U
    # In a true infinite chase every three consecutive vertices form an
    # induced P3. List the possible last-three contact patterns at the GFP.
    triples=np.zeros((k,k,k),dtype=bool)
    for t in T.values():triples|=t.any(axis=tuple(range(L-3)))
    print("Q",(s,h),"masks",masks,"window",L,"valid transition shapes",len(packed),
          "trace counts",counts,"surviving last triples",int(triples.sum()),
          "single-contact last triples",
          [tuple(masks[j] for j in v) for v in zip(*triples.nonzero())
           if all(masks[j].bit_count()==1 for j in v)][:16],
          "seconds",round(time.monotonic()-start,2),flush=True)

for s,h in [(1,0),(1,1),(1,3),(1,7),(2,0),(2,1),(2,3)]:
    experiment(s,h)
```
