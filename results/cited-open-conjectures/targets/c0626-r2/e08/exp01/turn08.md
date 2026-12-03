```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Simultaneous-anchor test. For a residual simplex of six triple sites,
# a failed surjective plane projection has an isolated-vertex scalar
# obstruction (turn 7). Split the six vertices into two triples. In the
# 5D residual direction space the barycentric variations supported on
# either triple form a 2-plane. A projection injective on BOTH planes
# cannot fail: every isolated-vertex functional kills one of the planes.
# At full rank six, intersect these planes with the full hyperplane and
# take one nonzero direction in each. The same argument works on the
# residual ten-sum slice cut out by that hyperplane (the cut target is 0).
#
# Test whether the full-site matchings interpolate ALL quadratic functions
# on the Grassmannian of matching annihilators. If yes, no two specified
# anchor determinants can have product zero on every eligible matching.
def match(t):
    if not t:
        yield ()
        return
    for j in range(1,len(t)):
        for q in match(t[1:j]+t[j+1:]):
            yield ((t[0],t[j]),)+q

D=np.array(list(match(tuple(range(10)))),dtype=np.int16)
assert D.shape==(945,5,2)
label=np.empty((945,10),dtype=int)
for t in range(5):
    for i in range(2):
        label[np.arange(945),D[:,t,i]]=t
eye=np.eye(5,dtype=np.int16)[:,:4]
B=eye[label]-eye[label[:,0,None]]
pairs4=list(combinations(range(4),2))
rng=np.random.default_rng(591317)
inv=np.array([0,1,3,2,4],dtype=np.int16)

def rank5(A):
    A=(A%5).astype(np.int16,copy=True)
    k=0
    for j in range(A.shape[1]):
        p=np.flatnonzero(A[k:,j])
        if not len(p): continue
        i=k+p[0]
        if i!=k: A[[i,k]]=A[[k,i]]
        row=(A[k,j:]*inv[A[k,j]])%5
        a=A[k+1:,j:].copy()
        A[k+1:,j:]=(a-a[:,:1]*row)%5
        k+=1
        if k==len(A): break
    return k

def det3(A):
    return (np.cross(A[:,0],A[:,1])*A[:,2]).sum(axis=1)

for r in (6,7):
    s=9-r
    coeff=np.array(list(product(range(5),repeat=s))[1:],dtype=np.int16)
    if r==7:
        ij=list(combinations(range(1,8),2))
        ex=np.stack([B[:,i,a]*B[:,j,b]-B[:,i,b]*B[:,j,a]
                     for i,j in ij for a,b in pairs4],axis=1).reshape(945,21,6)
    cols=r if r==6 else 21
    ii,jj=np.triu_indices(cols)
    dim=21 if r==6 else 196  # 231 quadrics minus 35 independent Pluecker quadrics
    for tips in range(5):
        h=Counter(); ex0=None
        trials=0
        # A basis 0,e1,...,er followed by s extra full sites; tips are
        # coordinate axes appearing in no extra. No hidden genericity test.
        while sum(h.values())<12 and trials<6000:
            trials+=1
            X=np.zeros((s,r),dtype=np.int16)
            X[:,tips:]=rng.integers(0,5,(s,r-tips))
            G=np.column_stack(((X.sum(axis=1)-1)%5,-X,np.eye(s,dtype=np.int16)))%5
            if (np.sum((coeff@G)%5,axis=1)==5).any(): continue
            # Five pair values, with the last fixed to zero, must annihilate
            # the Gale relations. Cofactors give all eligible annihilators,
            # as a vector (r=6) or a Pluecker vector (r=7).
            A=(G.T[D[:,:4,:]].sum(axis=2)%5).transpose(0,2,1)
            if r==6:
                q=np.stack([(-1)**i*det3(np.delete(A,i,axis=2))
                            for i in range(4)],axis=1)%5
                P=(B[:,1:r+1,:]*q[:,None,:]).sum(axis=2)%5
            else:
                q=[]
                for a,b in pairs4:
                    c,d=sorted(set(range(4))-{a,b})
                    q.append((-1)**(a+b-1)*(A[:,0,c]*A[:,1,d]-A[:,0,d]*A[:,1,c]))
                P=(ex*(np.stack(q,axis=1)%5)[:,None,:]).sum(axis=2)%5
            P=P[P.any(axis=1)]
            P=(P*inv[P[np.arange(len(P)),np.argmax(P!=0,axis=1)],None])%5
            U=np.unique(P,axis=0)
            M=(U[:,ii]*U[:,jj])%5
            z=rank5(M)
            assert z<=dim
            h[dim-z]+=1
            if ex0 is None or dim-z>ex0[0]:
                ex0=(dim-z,X.tolist(),len(P),len(U))
        print("full rank",r,"forced private axes",tips,"trials",trials,
              "quadratic interpolation deficiency -> accepted supports",sorted(h.items()),
              "worst (deficiency, extra sites after affine basis, eligible matchings, distinct annihilators)",
              ex0,flush=True)
```
