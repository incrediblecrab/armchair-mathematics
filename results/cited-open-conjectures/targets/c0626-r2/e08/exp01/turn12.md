```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

# Finish the six-label test on every four-private-tip core and heavy
# residual five-flat. Branch on a matching, not on all 3124 scalar labels.
iv=np.array([0,1,3,2,4],dtype=np.int16)
def vectors(r):
    return np.array(list(product(range(5),repeat=r)),dtype=np.int16)
def weights(r):
    return 5**np.arange(r-1,-1,-1,dtype=np.int32)
def project(V):
    pivot=V[np.arange(len(V)),np.argmax(V!=0,axis=1)]
    return ((V*iv[pivot,None])%5)@weights(V.shape[1])
V=vectors(7); w=weights(7); can=project(V)
dirs=np.flatnonzero(can==np.arange(len(V)))[1:]
Q=V[dirs]; qi=np.full(len(V),-1,dtype=np.int32);qi[dirs]=np.arange(len(Q))
V5=vectors(5); w5=weights(5)
U=V5[np.flatnonzero(project(V5)==np.arange(len(V5)))[1:]]

def match(t):
    if not t: yield ()
    else:
        for i in range(1,len(t)):
            for q in match(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)

def cores():
    T=vectors(3); base=(0,25,5,1)
    todo=set(combinations(sorted(set(range(125))-set(base)),2))
    order=np.array(list(permutations(range(6))))
    small=np.array([v for v in product(range(5),repeat=6) if sum(v)==5],dtype=np.int16)
    while todo:
        pair=min(todo); A=T[list(base+pair)]
        B=A[order]-A[order[:,0],None]
        a,b,c=(B[:,i] for i in (1,2,3))
        adj=np.stack([np.cross(b,c),np.cross(c,a),np.cross(a,b)],axis=2)
        det=(a*adj[:,:,0]).sum(axis=1)%5; ok=det!=0
        z=(((B[ok,4:,:]@adj[ok])%5)*iv[det[ok],None,None])%5
        orb=set(map(tuple,np.sort(z@weights(3),axis=1).tolist()))
        assert pair in orb and orb<=todo
        todo-=orb
        if not ((small@A%5)==0).all(axis=1).any():
            yield np.pad(A[-2:],((0,0),(4,0)))

def heavy(W):
    a=np.zeros((len(V),5),dtype=np.int32);a[W,0]=1;a=a.reshape((5,)*8)
    for k in range(7):
        a=np.moveaxis(a,k,0); b=np.empty_like(a)
        for t in range(5): b[t]=sum(np.roll(a[i],t*i,axis=-1) for i in range(5))
        a=np.moveaxis(b,0,k)
    h=a.reshape(-1,5)[dirs,0]
    order=np.argsort(-h,kind='stable')
    rank=np.empty(len(Q),dtype=np.int32);rank[order]=np.arange(len(Q))
    hs=h[order]; cutoff=len(W)+5*506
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
            for v,n in zip(j[ok][s>=5*506],s[s>=5*506]//5):
                yield Q[order[i]],Q[v],int(n)

def rowrank(A):
    A=A.copy()%5;k=0
    for j in range(A.shape[1]):
        p=np.flatnonzero(A[k:,j])
        if not len(p):continue
        i=k+p[0];A[[i,k]]=A[[k,i]]
        A[k]=(A[k]*iv[A[k,j]])%5
        A[k+1:]=(A[k+1:]-A[k+1:,j:j+1]*A[k])%5
        k+=1
        if k==len(A):break
    return k

def cover(rows,mode):
    # mode 0: arbitrary six labels; mode 1: the six triple-site labels
    # are a circuit with sum zero. Mode 2: four triple-site labels plus
    # a double-site pair f,2f (since 4/3=3 and 3/4=2 in F5).
    masks={}
    for i,row in enumerate(rows):
        for f in row: masks[f]=masks.get(f,0)|(1<<i)
    freq={f:m.bit_count() for f,m in masks.items()}
    ordered=sorted(rows,key=lambda r:(len(r),sum(freq[f] for f in r)))
    rows=[tuple(sorted(r,key=lambda f:-freq[f])) for r in ordered]
    masks={}
    for i,row in enumerate(rows):
        for f in row:masks[f]=masks.get(f,0)|(1<<i)
    def search(left,chosen):
        k=6-len(chosen)
        if mode and chosen:
            A=V5[list(chosen)];r=rowrank(A)
            if mode==1:
                if r<min(len(A),5):return None
                if len(A)==6 and (A.sum(axis=0)%5).any():return None
            else:
                proj=project5[list(chosen)]
                if len(set(proj))!=r or len(A)-r>1:return None
                if len(A)>r:
                    i,j=next((i,j) for i,j in combinations(range(len(A)),2) if proj[i]==proj[j])
                    if not any(not ((A[i]-s*A[j])%5).any() for s in (2,3)):return None
                if r>5:return None
        if not left:
            # Even a partial compatible cover is unresolved: unused labels
            # might extend it. Never exclude a flat on this basis.
            return chosen
        if not k:return None
        i=(left&-left).bit_length()-1
        for f in rows[i]:
            tail=left&~masks[f]
            ans=search(tail,chosen+(f,))
            if ans is not None:return ans
        return None
    return search((1<<len(rows))-1,())

project5=project(V5)
stats={m:Counter() for m in (1,2)}
examples={}
for X in cores():
    F=np.vstack((np.zeros((1,7),dtype=np.int16),np.eye(7,dtype=np.int16),X))
    B=Q@F.T%5
    eq={(i,j):int.from_bytes(np.packbits(B[:,i]==B[:,j],bitorder='little').tobytes(),'little')
        for i,j in combinations(range(10),2)}
    dual=[]; primal=[]
    for m in M:
        mask=(1<<len(Q))-1
        for i,j in m:mask&=eq[int(i),int(j)]
        if mask.bit_count()!=6:continue
        row=[]
        while mask:
            t=mask&-mask;row.append(t.bit_length()-1);mask^=t
        dual.append(row);primal.append(F[m[:,0]]-F[m[:,1]])
    E=np.array(primal,dtype=np.int16)
    hit=np.zeros(len(V),dtype=bool)
    for k in range(0,len(E),80):
        a=((U@E[k:k+80])%5)@w
        hit[can[a]]=True
    hit[0]=True
    center=(-2*F.sum(axis=0))%5
    W=((V[~hit[can]]+center)%5)@w
    normals=Q[np.array(dual)]
    value=(normals@center)%5
    for l,m,n in heavy(W):
        modes=(1,2) if n>=546 else (2,)
        p=int(np.flatnonzero(l)[0])
        b=(m-m[p]*l)%5
        q=int(np.flatnonzero(b)[0]); b=b*iv[b[q]]%5
        a=(l-l[q]*b)%5
        free=[j for j in range(7) if j not in (p,q)]
        r=(normals[:,:,free]-normals[:,:,p,None]*a[free]-normals[:,:,q,None]*b[free])%5
        ok=((r@w5)!=0).all(axis=1)
        scaled=((r[ok]*iv[value[ok],None])%5)@w5
        freq=np.bincount(scaled.ravel(),minlength=3125)[1:]
        N=int(ok.sum())
        for s in modes:stats[s]['heavy']+=1
        if int(np.partition(freq,-6)[-6:].sum())<N:continue
        rows=[tuple(sorted(set(t)-{0})) for t in scaled.tolist()]
        rows=list(set(rows))
        for s in modes:stats[s]['pass frequency']+=1
        if cover(rows,0) is None:continue
        for s in modes:
            stats[s]['arbitrary six-cover']+=1
            sol=cover(rows,s)
            if sol is not None:
                stats[s]['compatible partial or full cover']+=1
                if s not in examples:
                    examples[s]=(X.tolist(),l.tolist(),m.tolist(),n,sol)
for s,caps in ((1,(3,3,3,3,3,3)),(2,(2,3,3,3,3,4))):
    print("19 four-tip core orbits, all residual simplex embeddings; caps",caps,
          dict(stats[s]),"first unresolved (extra full sites, cut forms, holes, scaled forms)",
          examples.get(s),flush=True)
assert stats[1]['heavy']==208 and stats[2]['heavy']==1723
```
