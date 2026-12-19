```python
import itertools as it
import time
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

P = [(i,j) for i in range(9) for j in range(9-i)]
ix = {p:k for k,p in enumerate(P)}
E = np.eye(45,dtype=int)
sites = [(2,2),(3,2),(2,3),(3,3)]
R = []
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for x,y in P:
        p=(x+a[0],y+a[1]); q=(x+b[0],y+b[1])
        s=(p[0]+b[0],p[1]+b[1])
        if {p,q,s} <= ix.keys():
            R.append(E[ix[p]]+E[ix[q]]-E[ix[x,y]]-E[ix[s]])
R=np.array(R)
S=R[:,[ix[p] for p in sites]]
K,inv=np.unique(S,axis=0,return_inverse=True)
free=[p for p in P if p not in [(0,0),(8,0),(0,8)]]
L=np.zeros((45,42),dtype=int)
for k,p in enumerate(free): L[ix[p],k]=1
L[ix[8,0]]=L[ix[7,0]]
L[ix[0,8]]=L[ix[1,7]]
edges=[np.diff(E[[ix[p] for p in path]],axis=0) for path in
       ([(i,0) for i in range(9)],[(8-j,j) for j in range(9)],[(0,j) for j in range(9)])]
A=np.vstack([R]+[np.vstack((e[:-1]-e[1:],e[-1:])) for e in edges])@L
assert A.shape==(108,42)

# Recover the moves needed to select small actual witnesses. The previous
# exhaustive calculation found 100; this smaller search must recover all 100.
C=np.vstack((K,np.eye(4,dtype=int)))
X=np.array(list(it.product(range(-3,4),repeat=4)),dtype=int)
Y=X@C.T
order=np.argsort(abs(Y).sum(axis=1),kind="stable")
X,Y=X[order],Y[order]
live=np.ones(len(X),bool); live[0]=False
gg=[]
while live.any():
    j=int(live.argmax())
    gg.append(X[j])
    live[np.all((np.minimum(0,Y)<=Y[j])&(Y[j]<=np.maximum(0,Y)),axis=1)]=False
G=np.array(gg)
assert len(G)==100
GS=set(map(tuple,G)); Z=np.zeros(4,dtype=int)

@lru_cache(None)
def lr(b):
    lam,mu,nu=b
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)): return 0
    @lru_cache(None)
    def visit(i,used,last):
        if i==8: return int(used==mu)
        k=i+1; length=nu[i]-lam[i]
        caps=[mu[j]-used[j] if j==0 else min(mu[j]-used[j],used[j-1]-used[j])
              for j in range(k)]
        arr=[0]*8
        def row(j,rem,above):
            if j==k:
                if rem: return 0
                return visit(i+1,tuple(a+b for a,b in zip(used,arr)),tuple(arr))
            hi=min(rem,caps[j])
            if i: hi=min(hi,lam[i-1]+above-lam[i]-(length-rem))
            total=0
            for v in range(max(0,rem-sum(caps[j+1:])),hi+1):
                arr[j]=v
                total+=row(j+1,rem-v,above+last[j])
            arr[j]=0
            return total
        return row(0,length,0)
    return visit(0,(0,)*8,(0,)*8)

jobs={k:{} for k in it.product((2,3),(1,-1))}
hist=Counter()
for u in G:
    if u[0]>=0 or u[1]<=0: continue
    for v in G:
        if not (v[0]<0 and v[1]<u[1] and sum(v[:2])<min(0,sum(u[:2]))): continue
        if tuple(v-u) not in GS: continue
        tri=np.array([Z,u,v]); ell=-(tri@K.T).min(axis=0)
        nbr=np.unique(np.vstack([a+G for a in tri]),axis=0)
        nr=nbr@K.T
        nmin=int(np.all(nr+ell>=0,axis=1).sum())
        hist[nmin]+=1
        for (m,sign),pool in jobs.items():
            g=sign*np.array([0,0,1,-1])
            a=tri[np.argmax(tri@g)]
            for y in G[G@g>0]:
                w=m*a+y
                lb=np.maximum(ell,-((K@w)//m))
                key=tuple(lb)
                if key in pool: continue
                cnt=int(np.all(nr+lb>=0,axis=1).sum())
                pool[key]=(cnt,u.copy(),v.copy(),w.copy())
print("35 triangles: number of feasible single-move neighbors (including the vertices) at minimum slack:",
      sorted(hist.items()),flush=True)
rng=np.random.default_rng(76349)
best={k:10**9 for k in jobs}
t0=time.monotonic()
trials=Counter()
for rep in range(4):
    batches={}
    for key,pool in jobs.items():
        batches[key]=sorted(pool,key=lambda lb:(pool[lb][0],sum(lb)+rng.random()*4))
    for j in range(min(65,min(map(len,batches.values())))):
        for (m,sign),ll in batches.items():
            key=(m,sign)
            if best[key]==4 or time.monotonic()-t0>195: continue
            lb=ll[j]; cnt,u,v,w=jobs[key][lb]
            if cnt>=best[key]: continue
            rhs=np.r_[np.array(lb)[inv],np.zeros(24,int)]
            c=(rng.integers(1,12,84)@A[:84]).astype(float)
            opt=milp(c,integrality=np.ones(42),bounds=Bounds(-np.inf,np.inf),
                     constraints=LinearConstraint(A,rhs,np.inf),options={"time_limit":0.65})
            if opt.x is None: continue
            x=np.rint(opt.x).astype(int)
            assert np.all(A@x>=rhs)
            h=L@x
            b=tuple(tuple(map(int,e@h)) for e in edges)
            val=lr(b); trials[key]+=1
            assert val>=cnt>=4
            if val<best[key]:
                best[key]=val
                print("actual m,sign",key,"H(1)",val,"boundary",b,"at t=1; u,v,w",
                      [a.tolist() for a in (u,v,w)],"anchor rows [fixed i, increasing j]",
                      [h[[ix[i,jj] for jj in range(9-i)]].tolist() for i in range(9)],
                      flush=True)
        if all(v==4 for v in best.values()) or time.monotonic()-t0>195: break
    if all(v==4 for v in best.values()) or time.monotonic()-t0>195: break
print("verified anchor trials",dict(trials),"smallest exact full base counts",best,flush=True)
```
