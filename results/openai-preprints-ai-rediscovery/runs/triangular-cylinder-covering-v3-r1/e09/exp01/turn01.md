```python
import itertools as it
import numpy as np
from scipy.spatial import ConvexHull, HalfspaceIntersection
from scipy.optimize import minimize

rng = np.random.default_rng(349102)
T = np.array([[1.,0,1],[-1.,0,1],[0,1,-1],[0,-1,-1]])
TV = np.column_stack((T,np.ones(4)))
lam = np.linalg.inv(TV).T
one = np.array([0.,0,0,1])
pairs = np.array(list(it.combinations(range(7),2)))
triples = np.array(list(it.product(range(3),repeat=3)))
t6 = np.array(list(it.combinations(range(6),3)))

def residual(H):
    A = H[t6,:3]
    ok = np.abs(np.linalg.det(A)) > 1e-10
    x = np.linalg.solve(A[ok],-H[t6[ok],3,None])[:,:,0]
    return x[(x@H[:,:3].T + H[:,3] <= 1e-8).all(axis=1)]

def triangle(P):
    h = ConvexHull(P)
    normals = h.equations[:,:2]
    ang = np.unique(np.round(np.r_[np.arctan2(normals[:,1],normals[:,0]),
                                   np.arange(-12,12)*np.pi/12],11))
    n = np.c_[np.cos(ang),np.sin(ang)]
    d = (P@n.T).max(axis=0) + 1e-10
    a,b,c = np.array(list(it.combinations(range(len(n)),3))).T
    X = n[:,0,None]*n[:,1]-n[:,1,None]*n[:,0]
    x,y,z = X[a,b],X[b,c],X[c,a]
    ok = np.minimum.reduce([x,y,z]) > 1e-6
    a,b,c,x,y,z = [v[ok] for v in (a,b,c,x,y,z)]
    areas = (d[a]*y+d[b]*z+d[c]*x)**2/(2*x*y*z)
    k = areas.argmin()
    ix = [a[k],b[k],c[k]]
    return np.c_[n[ix],-d[ix]],areas[k]

def separators(F):
    # Work in values at the four tetrahedron vertices. For each triple
    # enumerate the extreme rays of its admissible separator-weight cone.
    L = np.stack([F[i,triples[:,i],:] for i in range(3)],axis=2)
    M = np.concatenate([TV@L,np.tile(-np.eye(3),(27,1,1))],axis=1)
    W = np.cross(M[:,pairs[:,0]],M[:,pairs[:,1]])
    W *= np.sign(W.sum(axis=2,keepdims=True))
    sums = W.sum(axis=2)
    W /= np.maximum(sums[:,:,None],1e-15)
    vals = W@M.transpose(0,2,1)
    good = (sums>1e-13) & (vals.max(axis=2)<3e-8)
    if not good.any(axis=1).all():
        return None
    h = W@L.transpose(0,2,1)
    omit = (good & (np.abs(h).max(axis=2)<2e-8)).any(axis=1)
    # Normalize to slack one at the reference center before averaging.
    return (h/np.maximum(-h[:,:,3,None],1e-12)*good[:,:,None])[~omit]

def brightness(H,p,q):
    H = np.vstack([H,np.c_[np.eye(3),-8*np.ones(3)],
                     np.c_[-np.eye(3),-8*np.ones(3)]])
    H = H[np.linalg.norm(H[:,:3],axis=1)>1e-10]
    P = HalfspaceIntersection(H,np.zeros(3)).intersections
    # Coordinates for the three chosen axes, third direction (p,q,1).
    P = P.copy()
    P[:,:2] -= P[:,2,None]*np.array([p,q])
    hull = ConvexHull(P)
    f = P[hull.simplices]
    normals = np.cross(f[:,1]-f[:,0],f[:,2]-f[:,0])/2
    weights = np.linalg.norm(normals,axis=1)
    N = normals/weights[:,None]
    N *= np.sign(N[np.arange(len(N)),np.argmax(abs(N),axis=1)])[:,None]
    _,first,ind = np.unique(np.round(N,8),axis=0,return_index=True,return_inverse=True)
    N = N[first]
    A = N*np.bincount(ind,weights=weights)[:,None]
    h = abs(A).sum(axis=0)/2
    i,j = np.triu_indices(len(N),1)
    v = np.cross(N[i],N[j])
    v = v[np.linalg.norm(v,axis=1)>1e-8]
    v /= (abs(v@A.T).sum(axis=1)/2)[:,None]
    return h,v

def metric(h,v,areas):
    # K_ij = G_ij/(h(e_i)*h(e_j)); v^T G v <= 1 normalizes scale.
    # This convex problem also optimizes the separate coordinate dilations.
    b = v*h
    u,w,z = b.T
    L = np.column_stack([b*b,2*u*w,2*u*z,2*w*z])
    cost = 2*areas/h
    def fun(x): return (cost/np.sqrt(x[:3])).sum()
    def jac(x): return np.r_[-cost/(2*x[:3]**1.5),0,0,0]
    def mat(x):
        a,b,c,d,e,f=x
        return np.array([[a,d,e],[d,b,f],[e,f,c]])
    def psd(x): return np.linalg.eigvalsh(mat(x))[0]
    def dpsd(x):
        u,w,z = np.linalg.eigh(mat(x))[1][:,0]
        return np.array([u*u,w*w,z*z,2*u*w,2*u*z,2*w*z])
    start=np.r_[np.full(3,min(.5,.8/(b*b).sum(axis=1).max())),0,0,0]
    r=minimize(fun,start,jac=jac,method='SLSQP',
               bounds=[(1e-10,1.000001)]*3+[(-1.000001,1.000001)]*3,
               constraints=[dict(type='ineq',fun=lambda x:1-L@x,jac=lambda x:-L),
                            dict(type='ineq',fun=psd,jac=dpsd)],
               options={'ftol':3e-10,'maxiter':180})
    x=r.x
    if psd(x)<-1e-6 or (L@x).max()>1.00001: return np.inf
    return fun(x)*np.sqrt((L@x).max())

out = []
for k in range(450):
    mode = k%3
    if mode==0:
        t = rng.uniform(.14,.83,4)
        p,q = rng.uniform(-2.5,2.5,2)
    else:
        delta = 10**rng.uniform(-2.5,-.35)
        split = rng.uniform(.34,.66)
        t = np.clip(np.array([split,split,1-split,1-split]) +
                    delta*rng.uniform(-1,.8,4),.06,.94)
        theta = rng.uniform(0,2*np.pi)
        speed = rng.uniform(0,2) if mode==1 else rng.uniform(.4,2)/delta
        p,q = speed*np.array([np.cos(theta),np.sin(theta)])
    A = np.array([-lam[2],-lam[3],lam[2]/t[0]+lam[3]/t[1]-one])
    B = np.array([-lam[0],-lam[1],lam[0]/t[2]+lam[1]/t[3]-one])
    R = residual(np.vstack([-lam,-A[2],-B[2]]))
    if len(R)<4: continue
    proj = R[:,:2]-R[:,2,None]*[p,q]
    if np.linalg.matrix_rank(proj-proj.mean(axis=0),tol=1e-8)<2: continue
    C,ac = triangle(proj)
    C = np.c_[C[:,:2],-C[:,:2]@[p,q],C[:,2]]
    ext = separators(np.stack([A,B,C]))
    if ext is None: continue
    areas = np.array([2*t[0]*t[1],2*t[2]*t[3],ac])
    for trial in range(3):
        coeff = np.ones(ext.shape[:2]) if trial==0 else rng.exponential(size=ext.shape[:2])**3
        H = (ext*coeff[:,:,None]).sum(axis=1)
        h,v = brightness(H,p,q)
        lower = (2*areas/h).sum()
        out.append((lower,mode,k,trial,t,p,q,areas,h,v))
print('bodies:',len(out))
for mode in range(3):
    records=sorted((r for r in out if r[1]==mode),key=lambda r:r[0])
    if not records: continue
    print('mode',mode,'affine-relative lower bound min/median, count below 1:',
          records[0][0],np.median([r[0] for r in records]),sum(r[0]<1 for r in records))
    scored=[(metric(r[-2],r[-1],r[-3]),i) for i,r in enumerate(records[:24])]
    val,i=min(scored)
    r=records[i]
    print('best tested metric ratio 2*cost/minShadow:',val,'seed/trial',r[2:4],
          'four cap intercepts',r[4],'transverse shear',r[5:7],'areas',r[-3])
```
