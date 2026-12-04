```python
from itertools import product
from collections import Counter
import numpy as np

def arrays(q, p):
    a = list(product(range(q + 1), repeat=p))
    return np.array(a, dtype=np.int16).reshape(len(a), p)

def graph(q, s, k, T, U):
    b, p = T.shape
    h = U.shape[1]
    n = (k-1)*q+s
    m3 = 2*q+s-p-h
    G = np.zeros((b,n,n), dtype=bool)
    for i in range(n):
        for j in range(i+1,n):
            if j < p or i >= n-h:
                e = True
            elif i < p and j >= n-h:
                e = T[:,i] + U[:,n-1-j] < m3
            elif i < p:
                e = j-p < T[:,i]
            elif j >= n-h:
                e = n-h-i <= U[:,n-1-j]
            else:
                e = j-i < q
            G[:,i,j] = e
    return G

def score(G):
    b,n,_ = G.shape
    L = np.ones((b,n),dtype=np.int16)
    R = L.copy()
    best = L[:,-1].copy()
    for gap in range(1,n):
        e = G.diagonal(gap,axis1=1,axis2=2)
        L,R = (np.maximum(L[:,:-1],e*(1+R[:,1:])),
               np.maximum(R[:,1:],e*(1+L[:,:-1])))
        np.maximum(best,L[:,-1],out=best)
    return best

def red_cycle_free(G,k):
    b,n,_=G.shape
    assert n<=32
    bits=np.left_shift(np.uint32(1),np.arange(n,dtype=np.uint32))
    pred=np.zeros((b,n),dtype=np.uint32)
    for j in range(1,n):
        pred[:,j]=np.bitwise_or.reduce((~G[:,:j,j])*bits[None,:j],axis=1)
    reach=pred.copy()
    for _ in range(k-2):
        new=np.zeros_like(reach)
        for j in range(1,n):
            new[:,j]=np.bitwise_or.reduce((~G[:,:j,j])*reach[:,:j],axis=1)
        reach=new
    return ~np.any(pred & reach,axis=1)

for q,s in ((3,1),(3,2),(4,1),(4,2)):
    totals=Counter()
    first_loss=None
    for p,h in product(range(q+1),repeat=2):
        A,D=arrays(q,p),arrays(q,h)
        m3=2*q+s-p-h
        total=len(A)*len(D)
        for lo in range(0,total,2048):
            ids=np.arange(lo,min(lo+2048,total))
            T,U=A[ids//len(D)],D[ids%len(D)]
            G3=graph(q,s,3,T,U)
            G4=graph(q,s,4,T,U)
            P3,P4=score(G3),score(G4)
            free3,free4=red_cycle_free(G3,3),red_cycle_free(G4,4)
            test=((m3<=2*q) &
                  (T.min(axis=1,initial=q)>=m3-q) &
                  (U.min(axis=1,initial=q)>=m3-q))
            assert np.array_equal(free3,test) and np.array_equal(free4,test)
            assert np.all(P3<=P4)
            assert np.array_equal(P4,score(graph(q,s,7,T,U)))
            tc,uc=np.minimum(T,m3),np.minimum(U,m3)
            assert np.array_equal(G3,graph(q,s,3,tc,uc))
            if m3<q:
                clip=graph(q,s,4,tc,uc)
                Pclip=score(clip)
                assert np.array_equal(free3,red_cycle_free(clip,4))
            else:
                Pclip=P4
            assert np.array_equal(Pclip,np.maximum(q,P3))
            avoid3=free3 & (P3<=q)
            avoid4=free4 & (P4<=q)
            losses=np.flatnonzero(avoid3 & ~avoid4)
            if len(losses) and first_loss is None:
                z=losses[0]
                first_loss=dict(p=p,h=h,t=T[z].tolist(),u=U[z].tolist(),
                                m3=m3,P3=int(P3[z]),P4=int(P4[z]),
                                clipped_P4=int(Pclip[z]))
            totals.update(dict(array_pairs=len(ids),cycle_free=int(sum(free3.tolist())),
                               avoiding_k3=int(sum(avoid3.tolist())),
                               avoiding_k4=int(sum(avoid4.tolist())),
                               raw_lift_losses=len(losses),
                               different_raw_scores=int(np.count_nonzero(P3!=P4))))
    print(dict(q=q,s=s,totals=dict(totals),first_raw_lift_loss=first_loss),
          flush=True)
```
