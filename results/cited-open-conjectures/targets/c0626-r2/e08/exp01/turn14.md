```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Test a certificate independent of the residual embedding: given ANY two
# 2-planes W1,W2, can the five full pairs be independent modulo BOTH?
# Failure implies the product of two nonzero Pluecker linear forms vanishes
# on every matching annihilator. Test for such products in the space of
# vanishing quadrics modulo the Grassmannian's own 35 relations.
iv=np.array([0,1,3,2,4],dtype=np.int16)
def echelon(A):
    A=(A%5).astype(np.int16,copy=True)
    piv=[];k=0
    for j in range(A.shape[1]):
        t=np.flatnonzero(A[k:,j])
        if not len(t):continue
        i=k+t[0]
        if i!=k:A[[i,k]]=A[[k,i]]
        A[k,j:]=A[k,j:]*iv[A[k,j]]%5
        a=A[k+1:,j:j+1].copy()
        A[k+1:,j:]=(A[k+1:,j:]-a*A[k,j:])%5
        piv.append(j); k+=1
        if k==len(A):break
    return A[:k],piv

def null(A):
    E,p=echelon(A)
    f=[i for i in range(A.shape[1]) if i not in p]
    N=np.zeros((A.shape[1],len(f)),dtype=np.int16)
    N[f]=np.eye(len(f),dtype=np.int16)
    for k in reversed(range(len(p))):
        j=p[k];N[j]=-(E[k,j+1:]@N[j+1:])%5
    return N

def cores():
    T=np.array(list(product(range(5),repeat=3)),dtype=np.int16)
    base=(0,25,5,1)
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
        orb=set(map(tuple,np.sort(z@np.array([25,5,1]),axis=1).tolist()))
        assert pair in orb and orb<=todo
        todo-=orb
        if not ((small@A%5)==0).all(axis=1).any():
            yield np.pad(A[-2:],((0,0),(4,0)))

def match(t):
    if not t: yield ()
    else:
        for i in range(1,len(t)):
            for q in match(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)
labels=np.empty((945,10),dtype=int)
for t in range(5):
    for i in range(2):labels[np.arange(945),M[:,t,i]]=t
B=np.eye(5,dtype=np.int16)[labels,:4]-np.eye(5,dtype=np.int16)[labels[:,0,None],:4]
p4=list(combinations(range(4),2)); p7=list(combinations(range(7),2))
ei,ej=np.array(p7).T
ex=np.stack([B[:,i+1,a]*B[:,j+1,b]-B[:,i+1,b]*B[:,j+1,a]
             for i,j in p7 for a,b in p4],axis=1).reshape(945,21,6)
drop={(p7.index((a,d)),p7.index((b,c))) for a,b,c,d in combinations(range(7),4)}
qi,qj=np.array([ij for ij in combinations_with_replacement(range(21),2) if ij not in drop]).T
assert len(qi)==196
def kernel(X):
    G=np.column_stack(((X.sum(axis=1)-1)%5,-X,np.eye(2,dtype=np.int16)))%5
    A=(G.T[M[:,:4,:]].sum(axis=2)%5).transpose(0,2,1)
    q=[]
    for a,b in p4:
        c,d=sorted(set(range(4))-{a,b})
        q.append((-1)**(a+b-1)*(A[:,0,c]*A[:,1,d]-A[:,0,d]*A[:,1,c]))
    P=(ex*(np.stack(q,axis=1)%5)[:,None,:]).sum(axis=2)%5
    P=P[P.any(axis=1)]
    U=np.unique(P*iv[P[np.arange(len(P)),np.argmax(P!=0,axis=1)],None]%5,axis=0)
    return null(U[:,qi]*U[:,qj])

# Restrict a putative product to each linear space {u wedge v : v arbitrary}.
# Its polarized symmetric matrix must have rank <=2 there. All 3x3 minors
# are cubics in the e coefficients of the putative vanishing quadric.
# If those cubics span every cubic, no nonzero coefficient vector survives.
# Evaluate at an unisolvent set for homogeneous degree three (char 5).
rng=np.random.default_rng(591317)
def cubic_test(K):
    e=K.shape[1]
    if e==0:return (0,0,0)
    eye=np.eye(e,dtype=np.int16)
    T=np.array([*eye,*[eye[i]+s*eye[j] for i,j in combinations(range(e),2) for s in (1,-1)],
                *[eye[i]+eye[j]+eye[k] for i,j,k in combinations(range(e),3)]],dtype=np.int16)
    d=len(T)
    if d>1100:return (-1,d,0)
    E=np.empty((0,d),dtype=np.int16)
    tr=np.array(list(combinations(range(6),3)))
    ri,ci=np.triu_indices(20)
    nalpha=0
    for u in rng.integers(0,5,(30,7),dtype=np.int16):
        if not u.any():continue
        free=[i for i in range(7) if i!=np.flatnonzero(u)[0]]
        v=np.eye(7,dtype=np.int16)[free]
        Z=(u[ei]*v[:,ej]-u[ej]*v[:,ei])%5
        bil=(Z[:,None,qi]*Z[None,:,qj]+Z[None,:,qi]*Z[:,None,qj])%5
        mats=((bil@K%5)@T.T)%5
        r,s,t=tr[ri].T
        a,b,c=tr[ci].T
        minors=(mats[r,a]*(mats[s,b]*mats[t,c]-mats[s,c]*mats[t,b])
                -mats[r,b]*(mats[s,a]*mats[t,c]-mats[s,c]*mats[t,a])
                +mats[r,c]*(mats[s,a]*mats[t,b]-mats[s,b]*mats[t,a]))%5
        E,_=echelon(np.vstack((E,minors)))
        nalpha+=1
        if len(E)==d:break
    return len(E),d,nalpha

h=Counter(); unresolved=[]
for X in cores():
    K=kernel(X)
    a,d,n=cubic_test(K)
    h[K.shape[1],a,d]+=1
    if a!=d:unresolved.append((X.tolist(),K.shape[1],a,d))
print("19 four-private-tip core classes: (#extra quadrics, rank of minor cubics,"
      " dimension of all cubics) -> classes",sorted(h.items()),flush=True)
print("not certified by cubic span",unresolved,flush=True)

# For each residual profile, determine which unordered splits into two
# triples guarantee the whole plane whenever BOTH projected triangles are
# noncollinear. This implication can be applied to arbitrary embeddings.
def images(rows,d):
    if len(rows)==6:
        if d==2:yield rows
        return
    opts=([(p,2) for p in product(range(5),repeat=2)] if d==2 else
          [((i,0),1) for i in range(5)]+[((0,1),2)] if d==1 else
          [((0,0),0),((1,0),1)])
    for p,r in opts:yield from images(rows+(p,),r)
P=np.array(list(images(((0,0),),0)),dtype=np.int16)
splits=[(t,tuple(i for i in range(6) if i not in t))
        for t in combinations(range(6),3) if t[0]==0]
def triangle(t):
    a,b,c=P[:,t[0]],P[:,t[1]],P[:,t[2]]
    x=b-a;y=c-a
    return (x[:,0]*y[:,1]-x[:,1]*y[:,0])%5!=0
both=np.array([triangle(s)&triangle(t) for s,t in splits])
bits=1<<np.arange(25,dtype=np.int32)
for caps in combinations_with_replacement(range(1,5),6):
    if sum(caps)!=18:continue
    C=np.array([a for a in product(*(range(v+1) for v in caps)) if sum(a)==10],dtype=np.int16)
    bad=[]
    for k in range(0,len(P),128):
        ss=C@P[k:k+128]%5
        bad.extend(np.bitwise_or.reduce(bits[5*ss[:,:,0]+ss[:,:,1]],axis=1)!=(1<<25)-1)
    failed=both[:,bad].sum(axis=1)
    print("caps",caps,"certifying splits",int((failed==0).sum()),"of 10",
          "fewest bad plane placements among splits",int(failed.min()),
          "best split",splits[int(np.argmin(failed))],flush=True)
```
