```python
import itertools as it
import time
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import differential_evolution

# Split one matching cylinder into two daughters with axes perpendicular
# to n. On every slice n.x=s allow the cheaper daughter to cover the WHOLE
# slice. This avoids imposing an affine score partition in advance.
# Even more permissively, price each slice at its cheapest direction in the
# entire pencil. Polygon edge directions suffice for this lower envelope.
T = np.array([[1.,0,1],[-1.,0,1],[0,1,-1],[0,-1,-1]])
TV = np.c_[T,np.ones(4)]
lam = np.linalg.inv(TV).T
facets = np.vstack([lam[:,:3],[0,0,1]])
FT = T[ConvexHull(T).simplices]
FT = np.cross(FT[:,1]-FT[:,0],FT[:,2]-FT[:,0])/2
ii,jj = np.triu_indices(6,1)
di,dj = np.triu_indices(5,1)
rng = np.random.default_rng(349861)
def stats(a,b,t,allpairs=False):
    # t = lambda_1+lambda_2 at the dividing plane. Opposite cap costs t^2.
    n = np.array([a,b,1.])
    n /= np.linalg.norm(n)
    P = np.vstack([T[:2],(t*T[:2,None,:]+(1-t)*T[None,2:,:]).reshape(4,3)])
    levels = P@n
    cuts = np.unique(levels)
    D = np.cross(n,facets)
    keep = np.linalg.norm(D,axis=1)>1e-12
    D = D[keep]
    D /= np.linalg.norm(D,axis=1)[:,None]
    # The width of each slice at each candidate direction is piecewise
    # affine between consecutive vertex heights. Crossing all vertex pairs
    # gives its support interval without reconstructing the slice polygon.
    q = np.cross(n,D)
    h = abs(D@FT.T).sum(axis=1)/2
    rr=[]
    for s in cuts:
        low,high=levels[ii],levels[jj]
        use=(np.minimum(low,high)<=s)&(s<=np.maximum(low,high))&(low!=high)
        i,j=ii[use],jj[use]
        X=P[i]+((s-levels[i])/(levels[j]-levels[i]))[:,None]*(P[j]-P[i])
        W=np.vstack([X,P[levels==s]])@q.T
        rr.append(np.ptp(W,axis=0)/h)
    R=np.array(rr)
    ids=np.arange(len(D))
    def integrate(ids):
        tot=0.
        V=R[:,ids]
        i,j=np.triu_indices(len(ids),1)
        for k,ds in enumerate(np.diff(cuts)):
            u=V[k]
            v=V[k+1]-u
            den=v[j]-v[i]
            ok=abs(den)>1e-15
            cross=(u[i[ok]]-u[j[ok]])/den[ok]
            breaks=np.sort(np.r_[0.,cross[(cross>0)&(cross<1)],1.])
            # Affine costs; midpoint integration is exact on each segment.
            mid=(breaks[1:]+breaks[:-1])/2
            tot+=ds*(np.diff(breaks)@np.min(u+mid[:,None]*v,axis=1))
        return 2*(t*t+tot)
    if not allpairs: return integrate(ids)
    best=min((integrate([i,j]),i,j) for i,j in it.combinations(ids,2))
    return integrate(ids),best,cuts,R,D

rows=[]
for k in range(6000):
    a,b=10**rng.uniform(-4,3,2)
    if k%4==0: a=0
    if k%4==1: b=0
    if k%5==0: t=.5
    else: t=rng.uniform(.15,.83)
    z=stats(a,b,t)
    rows.append((z,a,b,t))
for label,G in [('all',rows),('oblique',[r for r in rows if min(r[1:3])>.12]),
                ('far from half',[r for r in rows if abs(r[3]-.5)>.03])]:
    z,a,b,t=min(G)
    print(label,'best relaxed',z,'normal',(a,b,1),'split',t,'two directions',stats(a,b,t,True)[1])
print('relaxations below .999999:',sum(z<.999999 for z,*_ in rows))
# Differential search for small curvature or an actual strict loss.
def obj(v):
    a,b=np.exp(v[:2])
    return stats(a,b,v[2])
for amin in [.0004,.05,.4]:
    r=differential_evolution(obj,[(np.log(amin),4)]*2+[(.22,.74)],
        seed=int(10000*amin),maxiter=45,popsize=7,tol=1e-11,polish=True)
    a,b=np.exp(r.x[:2])
    z,pair,cuts,R,D=stats(a,b,r.x[2],True)
    print('amin',amin,'minimum',z,'a,b,t',a,b,r.x[2],'two',pair)
    if z<.99999:
        print('cuts',cuts.tolist(),'width/brightness at cuts',R.tolist(),'axes',D.tolist())
```

