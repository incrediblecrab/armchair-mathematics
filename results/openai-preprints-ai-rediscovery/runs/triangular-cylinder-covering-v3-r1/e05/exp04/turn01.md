```python
import numpy as np
from itertools import combinations, product
from scipy.spatial import ConvexHull
from scipy.optimize import linprog

def faces(P):
    K=ConvexHull(P)
    tris=P[K.simplices]
    a=np.cross(tris[:,1]-tris[:,0],tris[:,2]-tris[:,0])/2
    return K,a

def brightness_vertices(a):
    i,j=np.triu_indices(len(a),1)
    w=np.cross(a[i],a[j])
    w=w[np.linalg.norm(w,axis=1)>1e-10]
    w=w/(np.abs(w@a.T).sum(axis=1)/2)[:,None]
    return np.unique(np.round(w*np.where(w[np.arange(len(w)),np.abs(w).argmax(axis=1)]<0,-1,1)[:,None],11),axis=0)

def metric_relax(w):
    x,y,z=w.T
    A=np.array([2*x*y,2*x*z,2*y*z,-np.ones(len(w))]).T
    r=linprog([0,0,0,1],A_ub=A,b_ub=-(w*w).sum(axis=1),
              bounds=[(-1,1)]*3+[(0,None)],method='highs')
    return r.x

def section(P,edges,n,t):
    b=P[edges[:,0]]; d=P[edges[:,1]]-b
    h=b@n; g=d@n; use=abs(g)>1e-10
    q=(t-h[use])/g[use]
    pts=(b[use]+q[:,None]*d[use])[(q>=-1e-9)&(q<=1+1e-9),:2]
    if len(pts)<3 or np.linalg.matrix_rank(pts[1:]-pts[0],tol=1e-9)<2: return 0.
    return ConvexHull(pts).volume*min(abs(n))/abs(n[2])

def best_slice(P,K,n):
    edges=np.unique(np.sort(np.concatenate([K.simplices[:,[i,j]] for i,j in combinations(range(3),2)]),axis=1),axis=0)
    ts=np.unique(np.round(P@n,11))
    vals=[section(P,edges,n,t) for t in ts]
    best=max(vals)
    for i,(l,r) in enumerate(zip(ts,ts[1:])):
        m=section(P,edges,n,(l+r)/2)
        a=2*(vals[i]+vals[i+1]-2*m); b=vals[i+1]-vals[i]-a
        if a<0 and 0 < -b/(2*a) < 1:
            best=max(best,vals[i]-b*b/(4*a))
    return best

rng=np.random.default_rng(2160)
SS=np.array(list(product([-1,1],[-1,1],[1])))
cube=np.array(list(product([-1,1],repeat=3)))
octa=np.vstack([np.eye(3),-np.eye(3)])
tet=cube[cube.prod(axis=1)>0]
def rotated(P):
    U,_,V=np.linalg.svd(rng.normal(size=(3,3)))
    return P@(U@V)
for kind,make in [('box',lambda:rotated(cube*rng.uniform(.4,2,3))),
                  ('octa',lambda:rotated(octa*rng.uniform(.4,2,3))),
                  ('tet',lambda:rotated(tet*rng.uniform(.4,2,3))),
                  ('random',lambda:rng.normal(size=(10,3)))]:
    rows=[]
    for j in range(24):
        P=make(); K,a=faces(P)
        p,q,r,t=metric_relax(brightness_vertices(a))
        G=np.array([[1,p,q],[p,1,r],[q,r,1]])
        S=max(best_slice(P,K,s) for s in SS)
        rows.append((2*S*np.sqrt(t),np.linalg.eigvalsh(G)[0],j))
    print(kind,'worst signed-section lower certificate, LP-metric eigenvalue, index:',min(rows),
          'uncertified:',sum(z[0]<1-1e-7 for z in rows),'/24')
```
