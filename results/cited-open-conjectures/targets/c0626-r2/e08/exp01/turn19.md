```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

iv=np.array([0,1,3,2,4],dtype=np.int16)
def vectors(d):
    return np.array(list(product(range(5),repeat=d)),dtype=np.int16)
def weights(d):
    return 5**np.arange(d-1,-1,-1,dtype=np.int32)
def project(A):
    return ((A*iv[A[np.arange(len(A)),np.argmax(A!=0,axis=1)],None])%5)@weights(A.shape[1])
def echelon(A):
    A=A.copy()%5;p=[];k=0
    for j in range(A.shape[1]):
        t=np.flatnonzero(A[k:,j])
        if not len(t):continue
        i=k+t[0];A[[i,k]]=A[[k,i]]
        b=A[k,j:]*iv[A[k,j]]%5
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j:j+1]*b)%5
        p.append(j);k+=1
        if k==len(A):break
    return p
def match(t):
    if not t:yield ()
    else:
        for i in range(1,len(t)):
            for q in match(t[1:i]+t[i+1:]):yield ((t[0],t[i]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)
T=vectors(2);V=vectors(7);V5=vectors(5)
w=weights(7);w5=weights(5);can=project(V)
dirs=np.flatnonzero(can==np.arange(len(V)))[1:]
Q=V[dirs];qi=np.full(len(V),-1,dtype=np.int32);qi[dirs]=np.arange(len(Q))
proj5=V5[np.flatnonzero(project(V5)==np.arange(len(V5)))[1:]]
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

def cover(rows,maximum):
    rows=sorted(set(rows),key=lambda x:(len(x),x))
    masks={}
    for i,t in enumerate(rows):
        for f in t:masks[f]=masks.get(f,0)|(1<<i)
    def search(left,k):
        if not left:return ()
        if not k:return None
        i=(left&-left).bit_length()-1
        for f in rows[i]:
            tail=left&~masks[f]
            ans=search(tail,k-1)
            if ans is not None:return (f,)+ans
        return None
    return search((1<<len(rows))-1,maximum)

capslist=[(2,3,3,3,3,4),(3,3,3,3,3,3)]
layers=[np.array([a for a in product(*(range(v+1) for v in c)) if sum(a)==10],
                 dtype=np.int16) for c in capslist]
pp=list(combinations(range(5),2))
drop={(pp.index((a,d)),pp.index((b,c))) for a,b,c,d in combinations(range(5),4)}
ii,jj=np.array([p for p in combinations_with_replacement(range(10),2) if p not in drop]).T
assert len(ii)==50

# Only these two non-four-tip rank-seven parents had a sufficiently heavy
# flat in turn 17. First recompute the matching normals directly from point
# evaluations. On each heavy flat compare the necessary 5 simplex quadrics
# with the restricted quadratic deficiency; independently run the six-cover.
parents=[(1,1,4,4,5,5,5,5,10,20),(0,0,1,1,4,4,5,5,20,20)]
for g in parents:
    G=T[list(g)]
    i,j=next((i,j) for i,j in combinations(range(1,10),2)
             if (int(G[i,0])*int(G[j,1])-int(G[i,1])*int(G[j,0]))%5)
    free=[t for t in range(1,10) if t not in (i,j)]
    G=G[[0]+free+[i,j]]
    a,b=map(int,G[-2]);c,d=map(int,G[-1])
    F=np.vstack((np.zeros((1,7),dtype=np.int16),np.eye(7,dtype=np.int16),
                 (-iv[(a*d-b*c)%5]*np.array([[d,-c],[-b,a]])@G[1:8].T)%5))
    assert not (G.T@F%5).any()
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
        a=((proj5@E[k:k+80])%5)@w
        hit[can[a]]=True
    hit[0]=True
    center=(-2*F.sum(axis=0))%5
    W=((V[~hit[can]]+center)%5)@w
    normals=Q[np.array(dual)]
    value=(normals@center)%5
    stats=[Counter(),Counter()]
    for l,m,n in heavy(W):
        p=int(np.flatnonzero(l)[0])
        b=(m-m[p]*l)%5
        q=int(np.flatnonzero(b)[0]);b=b*iv[b[q]]%5
        a=(l-l[q]*b)%5
        free=[j for j in range(7) if j not in (p,q)]
        r=(normals[:,:,free]-normals[:,:,p,None]*a[free]-normals[:,:,q,None]*b[free])%5
        ok=((r@w5)!=0).all(axis=1)
        x,y=r[ok,0],r[ok,1]
        z=np.stack([x[:,i]*y[:,j]-x[:,j]*y[:,i] for i,j in pp],axis=1)%5
        deficiency=50-len(echelon(z[:,ii]*z[:,jj]))
        scaled=((r[ok]*iv[value[ok],None])%5)@w5
        rows=[tuple(sorted(set(t)-{0})) for t in scaled.tolist()]
        arbitrary=cover(rows,6)
        H=V[W]
        H=H[((H@l)%5==0)&((H@m)%5==0)][:,free]
        assert len(H)==n
        # A true barycentric functional b_i has at least as many occurrences
        # of every scalar value on W intersect H as on the residual layer.
        # Apply this independent necessary restriction to each scaled label.
        hv=H@V5.T%5
        counts=np.stack([(hv==s).sum(axis=0) for s in range(5)],axis=1)
        for h,(caps,L) in enumerate(zip(capslist,layers)):
            if n<len(L):continue
            allowed=np.zeros(3125,dtype=bool)
            for i,c in enumerate(caps):
                need=np.bincount(L[:,i],minlength=5)
                for t in range(c+1,5):
                    allowed|=(counts[((t*V5)%5)@w5]>=need).all(axis=1)
            filtered=[tuple(f for f in row if allowed[f]) for row in rows]
            ans=cover(filtered,6) if arbitrary is not None else None
            stats[h][n,deficiency,arbitrary is not None,ans is not None]+=1
            if deficiency>=5 and ans is not None:
                print("UNRESOLVED",g,caps,"flat",l,m,"labels",ans,flush=True)
    for caps,hh in zip(capslist,stats):
        print("Gale",g,"capacities",caps,
              "(flat holes, restricted deficiency, arbitrary six-cover, marginal six-cover):",
              sorted(hh.items()),flush=True)

# Independent finite check of the rank <=2 residual exclusion (six
# distinct sites; any affine basis can be the first three after relabeling).
# Sort capacities only AFTER normalizing the support, trying every assignment.
from itertools import permutations
base=(0,5,1)
rest=sorted(set(range(25))-set(base))
small=np.array([a for a in product(range(5),repeat=6) if sum(a)==5],dtype=np.int16)
U=np.array([base+t for t in combinations(rest,3)],dtype=np.int16)
Z=((small@T[U])%5==0).all(axis=2)
for caps in combinations_with_replacement(range(1,5),6):
    if sum(caps)!=18:continue
    ass=np.array(sorted(set(permutations(caps))),dtype=np.int16)
    C=(small[:,None,:]<=ass[None,:,:]).all(axis=2)
    num=Z.astype(np.int16)@C.astype(np.int16)
    print("rank-two residual",caps,"support/capacity cases",num.size,
          "minimum number of distinct 5-sum count vectors",int(num.min()),flush=True)
```
