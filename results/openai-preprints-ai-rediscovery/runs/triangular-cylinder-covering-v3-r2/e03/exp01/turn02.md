```python
import numpy as np
from itertools import combinations
from scipy.spatial import ConvexHull
from scipy.optimize import differential_evolution

# Blow up the perturbed face using h=(X+t-1)/eps, in coordinates (t,Y,h).
# This computes the first-order coefficient directly, without subtracting
# nearly equal physical brightnesses. Use the horizontal bulk split t=1/2.
def hull(v):
    v=np.unique(np.round(v,12),axis=0)
    if len(v)<4 or np.linalg.matrix_rank(v[1:]-v[0],tol=1e-10)<3: return None
    h=ConvexHull(v)
    tr=h.simplices
    edges=np.unique(np.sort(np.vstack((tr[:,[0,1]],tr[:,[0,2]],tr[:,[1,2]])),axis=1),axis=0)
    vec=np.cross(v[tr[:,1]]-v[tr[:,0]],v[tr[:,2]]-v[tr[:,0]])
    return v,edges,vec,np.unique(h.equations[:,:3].round(10),axis=0)

def split(P,n,c):
    v,e,_,_=P
    d=v@n-c
    if max(d)<1e-10: return P,None
    if min(d)>-1e-10: return None,P
    i,j=e.T
    ok=((d[i]<-1e-10)&(d[j]>1e-10))|((d[j]<-1e-10)&(d[i]>1e-10))
    i,j=i[ok],j[ok]
    q=v[i]+(d[i]/(d[i]-d[j]))[:,None]*(v[j]-v[i])
    return tuple(hull(np.vstack((v[m],q))) for m in (d<=1e-10,d>=-1e-10))

def cap_cost(P,b):
    if P is None: return 0.,np.zeros(3)
    _,_,vec,n=P
    i,j=np.triu_indices(len(n),1)
    dirs=np.cross(n[i],n[j])
    # Physical norm divided by b tends to sqrt((1+1/b^2)dt^2+dY^2).
    norm=np.hypot(np.sqrt(1+1/b**2)*dirs[:,0],dirs[:,1])
    dirs=dirs[norm>1e-8]/norm[norm>1e-8,None]
    val=np.abs(vec@dirs.T).sum(axis=0)/4
    k=val.argmin()
    return val[k],dirs[k]

depth=24.
F=np.array([[0,0,0],[1,-1,0],[1,1,0]],float)
def objective(z,a,b,details=False):
    f,k0,k1,k2=z
    P=hull(np.vstack((F,F-[0,0,depth],[a,a*f,1.])))
    _,U=split(P,np.array([1.,0,0]),.5)
    L,C=split(U,np.array([-k2,-k1,1.]),k0)
    bulk=ConvexHull(np.unique(L[0][:,[0,2]],axis=0)).volume-depth/2
    cap,axis=cap_cost(C,b)
    if details: return bulk,cap,axis.round(5)
    return bulk+cap

# Low b favors sloping cap directions. b=1 is the most favorable endpoint
# for n>=2; also probe the endpoint where the tetrahedral longest edges tie.
# Stratify the apex height to avoid the trivial a -> 0 attraction.
for a in (1/32,1/4,1/2,3/4,31/32):
    uncut=1/(8*(1-a)) if a<=.5 else .5-1/(8*a)
    for b in (1.,1/np.sqrt(2)):
        res=differential_evolution(objective,[(-1,1),(-5,3),(-4,4),(-4,4)],
             args=(a,b),popsize=6,maxiter=32,seed=310+int(a*256),polish=False,tol=1e-7)
        print("a,b",round(a,5),round(b,5),"uncut",round(uncut,7),
              "best",round(res.fun,8),"target",.125,
              "bulk,cap,axis",objective(res.x,a,b,True),
              "f,k0,k1,k2",res.x.round(5),flush=True)
```
