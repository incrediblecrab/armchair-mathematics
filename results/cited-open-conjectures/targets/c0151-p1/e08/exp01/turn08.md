```python
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"
import itertools as it
import time
import numpy as np
import networkx as nx

codes=['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
X=((np.arange(1024)[:,None]>>np.arange(10))&1).astype(np.int32)
pc=X.sum(1)
# Nested subset pairs index the quadratic Bernstein coefficients on all
# 10! weight-order cones. Self-pairs are included; zero weights are allowed.
I,K=np.where((np.arange(1024)[:,None]&np.arange(1024))==np.arange(1024)[:,None])
S=np.empty((1024,1024),np.uint16)
S[I,K]=np.arange(len(I),dtype=np.uint16)
Npair=pc[I]*pc[K]
tri=[(i,j) for i in range(10) for j in range(i,10)]
tail=np.array(list(it.permutations(range(7))),dtype=np.uint8)
def orders(prefix):
    other=np.array(sorted(set(range(10))-set(prefix)),np.uint8)
    suf=other[tail]
    p=np.concatenate([np.broadcast_to(prefix,(len(suf),3)),suf],axis=1)
    return np.bitwise_or.accumulate(np.left_shift(1,p.astype(np.uint16)),axis=1)
def polar(A):
    return ((X@A)[I]*X[K]).sum(1)
def masks(predicates):
    packs=[]
    for j in range(0,len(predicates),64):
        v=np.stack(predicates[j:j+64],axis=1)
        if v.shape[1]<64: v=np.pad(v,((0,0),(0,64-v.shape[1])))
        packs.append(np.packbits(v,axis=1,bitorder="little").copy().view("<u8").ravel())
    return packs
def test(R,pack):
    # Reject a witness as soon as one of its polar coefficients is negative.
    out=np.zeros(len(R),bool)
    idx=np.arange(len(R))
    for B in pack:
        if not len(idx): break
        r=R[idx]
        active=np.full(len(r),np.uint64(2**64-1))
        for i,j in pairs:
            active &= B[S[r[:,i],r[:,j]]]
        out[idx[active!=0]]=True
        idx=idx[active==0]
    return out
pairs=sorted(tri,key=lambda ij:(ij[1]-ij[0],ij[0]))
start=time.monotonic()
for g in [6,4,0,7,10,11,1,2,3,5,8,9,12,13,14,15,16,17,18,19,20]:
    if time.monotonic()-start>213:break
    G=nx.from_graph6_bytes(codes[g].encode())
    A=nx.to_numpy_array(G,dtype=np.int32)
    edges=polar(A)
    ind=np.flatnonzero(((X@A)*X).sum(1)==0)
    unions=np.unique((ind[:,None]|ind).ravel())
    col=set(np.unique((unions[:,None]|ind).ravel()))
    cuts=[1023^s for s in col if not any((s|1<<i) in col for i in range(10) if not s>>i&1)]
    indep=[s for s in ind if 1023^s in col]
    C={s:polar(A*(1-np.outer(X[1023^s],X[1023^s]))) for s in set(cuts+indep)}
    D={s:4*Npair-6*edges-3*c for s,c in C.items()}
    dp=masks([D[s]>=0 for s in cuts])
    # At eta=k/64 tangent-line minorants of 81(e/n^2)^2/4 turn
    # the independent-deletion J certificate into quadratic cone tests.
    jp=masks([4*64**2*D[s]+81*(64*k*C[s]-k*k*Npair)>=0
              for s in indep for k in (3,5,7,9,11,13,15,16)])
    gm=nx.algorithms.isomorphism.GraphMatcher(G,G)
    autos=[tuple(a[i] for i in range(10)) for a in gm.isomorphisms_iter()]
    todo=set(it.permutations(range(10),3))
    stats=np.zeros(3,np.int64); difficult=[]
    while todo:
        prefix=min(todo)
        orbit={tuple(a[i] for i in prefix) for a in autos}
        todo-=orbit
        R=orders(prefix)
        hit=test(R,dp)
        residual=R[~hit]
        hit2=test(residual,jp)
        nleft=len(residual)-hit2.sum()
        stats+=len(orbit)*np.array([hit.sum(),hit2.sum(),nleft])
        if nleft: difficult.append((int(nleft),prefix))
    print("core",g,"aut",len(autos),"order-cones D, J-tangent, remaining",stats.tolist(),
          "worst prefix",max(difficult,default=None),"elapsed",round(time.monotonic()-start,1),flush=True)
```
