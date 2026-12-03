```python
import itertools
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import differential_evolution
from time import monotonic

# Coordinates (X,Y,t), with physical coordinates (bX,bY,t).
# The involution (X,Y,t) -> (Y,X,1-t) exchanges the two altered faces.
V = np.array([[1.,0,0],[-1.,0,0],[0,1.,1],[0,-1.,1]])
def poly(V):
    if len(V)<4:
        return None
    h=ConvexHull(V)
    return (V,h.simplices,h.equations[:,:3])

def cut(P,n,c):
    if P is None:
        return None,None
    v,tr,_=P
    d=v@n-c
    if d.max()<1e-12: return P,None
    if d.min()>-1e-12: return None,P
    i,j=tr.ravel(),tr[:,[1,2,0]].ravel()
    k=(d[i]<-1e-12)&(d[j]>1e-12) | (d[j]<-1e-12)&(d[i]>1e-12)
    i,j=i[k],j[k]
    q=v[i]+(d[i]/(d[i]-d[j]))[:,None]*(v[j]-v[i])
    return tuple(poly(np.unique(np.vstack([v[sel],q]).round(13),axis=0))
                 for sel in (d<=1e-12,d>=-1e-12))

def brightness(P,b):
    if P is None: return 0.,np.zeros(3)
    v,tr,n=P
    # Merge normals only to enumerate ray directions; use all triangle areas.
    n=np.unique(n.round(11),axis=0)
    i,j=np.triu_indices(len(n),1)
    dirs=np.cross(n[i],n[j])
    dirs=dirs[np.linalg.norm(dirs,axis=1)>1e-9]
    dirs=dirs/np.linalg.norm(dirs*[b,b,1],axis=1)[:,None]
    p,q,r=v[tr[:,0]],v[tr[:,1]],v[tr[:,2]]
    vals=(b*b/4)*np.abs(np.cross(q-p,r-p)@dirs.T).sum(axis=0)
    k=vals.argmin()
    return vals[k],dirs[k]*[b,b,1]

def evaluate(z,b,eps,detail=False):
    a,f,s,k0,k1,k2=z
    p=np.array([1-a+eps,a*f,a])
    H=poly(np.vstack([V,p,p[[1,0,2]]*[1,1,-1]+[0,0,1]]))
    # Upper bulk and cap; lower cells obtained by involution.
    # Midcut t=1/2+eps*s*(X-Y). Cap cut
    # X+t-1=eps*(k0 + k1*Y + k2*(2*t-1)).
    _,up=cut(H,np.array([-eps*s,eps*s,1]),.5)
    bulk,cap=cut(up,np.array([1,-eps*k1,1-2*eps*k2]),1+eps*(k0-k2))
    h,dh=brightness(H,b)
    u,du=brightness(bulk,b)
    v,dv=brightness(cap,b)
    score=(4*(u+v)-h)/(b*eps)
    if detail: return score,(h,u,v),np.round([dh,du,dv],6)
    return score

start=monotonic()
bounds=[(.002,.998),(-1,1),(-1,1),(-1.5,1.5),(-2,2),(-2,2)]
for b in (1.01,2.,8.):
    eps=.025
    res=differential_evolution(evaluate,bounds,args=(b,eps),seed=517,
                               popsize=5,maxiter=23,polish=False,tol=.0001)
    print("b",b,"parameters",res.x.round(7),flush=True)
    for e in (.025,.005,.001):
        print("eps",e,"normalized excess, (hull,bulk,cap), axes:",
              evaluate(res.x,b,e,True),flush=True)
print("seconds",round(monotonic()-start,1))
```
