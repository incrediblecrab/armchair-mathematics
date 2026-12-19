```python
from itertools import product
from math import comb, prod
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

b = np.array([6, 7, 13, 13], dtype=np.int16)
T = np.array(list(product(*(range(int(h)+1) for h in b))), dtype=np.int16)
W = np.array([prod(comb(int(h), int(k)) for h,k in zip(b,u)) for u in T], dtype=np.int64)
def minima(z):
    return np.maximum(z,0).sum(axis=-1), np.maximum(-z,0).sum(axis=-1)
I,Z = minima(2*T-b)
ok = (I>=3)&(Z>=6)
isp = (T[:,0]+T[:,1]>=8)&(T[:,2]+T[:,3]<=10)
assert np.all(ok[isp]) and W.sum()==2**39
O,P = T[ok&~isp],T[isp]
wo,wp = W[ok&~isp],W[isp]
def K(d,t):
    r=d-(d-t)%2
    return (1<<(d-r))*sum(comb(r,j) for j in range((r-t)//2+1))
splits = {d:K(d,3)*K(39-d,6) for d in range(3,34)}
M=max(splits.values())
assert M==wp.sum()==26109247360
print("types, self-feasible, product, outsiders:",len(T),sum(ok),len(P),len(O))
print("benchmark, splits, total outsider weight:",M,[d for d in splits if splits[d]==M],wo.sum(),flush=True)

def bad(u,V):
    x,y=minima(u+V-b)
    return (x<3)|(y<6)
def bothmin(V):
    m1=m0=39
    for i,u in enumerate(V):
        x,y=minima(u+V[i:]-b)
        m1=min(m1,int(x.min())); m0=min(m0,int(y.min()))
    return m1,m0
D=np.stack([bad(u,P) for u in O])
print("outsider-product edges:",int(D.sum()),"product minima:",bothmin(P),flush=True)
rs,cs=np.nonzero(D)
n,m=D.shape
s,t=n+m,n+m+1
r=np.concatenate((np.full(n,s),rs,n+np.arange(m)))
c=np.concatenate((np.arange(n),n+cs,np.full(m,t)))
# Each implication carries at most the source capacity of its tail.
cap=np.concatenate((wo,wo[rs]+1,wp))
assert cap.max()<2**31
G=csr_matrix((cap.astype(np.int32),(r,c)),shape=(t+1,t+1))
f=maximum_flow(G,s,t)
R=(G.astype(np.int64)-f.flow).tocsr()
R.eliminate_zeros()
assert np.all(R.data>0)
reach=breadth_first_order(R,s,directed=True,return_predecessors=False)
A=reach[reach<n]
B=np.flatnonzero(D[A].any(axis=0)) if len(A) else np.array([],dtype=int)
gain=int(wo[A].sum()-wp[B].sum())
assert gain==int(wo.sum())-int(f.flow_value)
print("root closure: flow, gain, selected outsiders, deleted product types, added and deleted weights:",
      int(f.flow_value),gain,len(A),len(B),int(wo[A].sum()),int(wp[B].sum()),flush=True)
singleton=wo-D.astype(np.int64)@wp
best=int(singleton.argmax())
print("best singleton and gain:",O[best].tolist(),int(singleton[best]))
conflicts=sum(int(bad(O[i],O[A[j+1:]]).sum()) for j,i in enumerate(A))
print("selected outsider-conflict pairs:",conflicts)
if gain>0 and conflicts==0:
    V=np.concatenate((O[A],np.delete(P,B,axis=0)))
    weight=sum(prod(comb(int(h),int(k)) for h,k in zip(b,u)) for u in V)
    print("candidate weight and minima:",weight,bothmin(V))
    print("types:",V.tolist())
```
