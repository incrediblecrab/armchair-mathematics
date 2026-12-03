```python
import itertools as it
import time
import numpy as np
from scipy.spatial import ConvexHull, QhullError

# Free the triangles from the requirement that they cover a fixed seed body.
# For each forbidden triple separately, maximize the homothety factor of a
# reference tetrahedron admitted by its separator. Then intersect the winners.
rng = np.random.default_rng(448731)
clock = time.monotonic
start = clock()
T = np.array([[1.,0,1],[-1.,0,1],[0,1,-1],[0,-1,-1]])
TV = np.c_[T,np.ones(4)]
tri = np.array(list(it.product(range(3),repeat=3)))
i4,j4 = np.triu_indices(4,1)
i9,j9 = np.triu_indices(9,1)
E = np.eye(3)
box = np.r_[E,-E]/5
V = np.array([[0.,1.],[-.5,0.],[.5,0.]])
def initial(vert,split):
    v = V[vert]
    a,b = V[(vert+1)%3],V[(vert+2)%3]
    u = split*a+(1-split)*b
    return np.r_[np.stack([V*[1.,-1.],np.stack([v,a,u]),np.stack([v,u,b])]).ravel(),
                 0.,0.]

def forms(X):
    pts = X[:18].reshape(3,3,2)
    dx = np.roll(pts,-1,axis=1)-pts
    area = (pts[:,:,0]*dx[:,:,1]-pts[:,:,1]*dx[:,:,0]).sum(axis=1)/2
    if np.min(abs(area)) < 1e-8: return None
    n = np.stack([dx[:,:,1],-dx[:,:,0]],axis=2)*np.sign(area)[:,None,None]
    off = -np.sum(n*pts,axis=2)
    F = np.zeros((3,3,4))
    F[0,:,0],F[0,:,2] = n[0].T
    F[1,:,1:3] = n[1]
    F[2,:,1:3] = n[2]
    F[2,:,0] = -n[2]@X[18:20]
    F[:,:,3] = off
    o = np.r_[pts[0].mean(axis=0)[0],0.,pts[0].mean(axis=0)[1]]
    return F,abs(area),o,np.array([[0.,1,0],[1.,0,0],[1.,X[18],X[19]]])

def candidates(F,o,ref):
    # For admissible w, normalize by -L_w(o)>0. Minimizing the largest
    # normalized vertex value is linear-fractional on each max-vertex cone.
    # Enumerate its extreme rays: tie of two vertex values, or w_i = 0.
    L = np.stack([F[k,tri[:,k]] for k in range(3)],axis=1)
    slopes = (ref-o)@L[:,:,:3].transpose(0,2,1)
    at = L[:,:,:3]@o+L[:,:,3]
    walls = np.concatenate([slopes[:,i4]-slopes[:,j4],np.broadcast_to(E,(27,3,3))],axis=1)
    walls /= np.maximum(np.linalg.norm(walls,axis=2,keepdims=True),1e-30)
    W = np.cross(walls[:,i9],walls[:,j9])
    W *= np.sign(W.sum(axis=2,keepdims=True))
    ok = W.min(axis=2)>=-1e-12
    W = W.clip(min=0.)
    W /= np.maximum(W.sum(axis=2,keepdims=True),1e-30)
    den = -(W@at[:,:,None])[:,:,0]
    ok &= den>1e-12
    n = (W@L[:,:,:3])/np.maximum(den[:,:,None],1e-12)
    cost = (n@(ref-o).T).max(axis=2)
    rank = np.where(ok,cost,np.inf)
    j = rank.argmin(axis=1)
    return n[np.arange(27),j],n,ok

def geometry(H,d,a,details=False):
    eq = ConvexHull(np.vstack([H,box])).equations
    P = -eq[:,:3]/eq[:,3,None]
    f = P[ConvexHull(P).simplices]
    A = np.cross(f[:,1]-f[:,0],f[:,2]-f[:,0])/2
    h = abs(d@A.T).sum(axis=1)/2
    rel = a/h
    if details: return 2*rel.sum(),rel,P,A
    return 2*rel.sum()

def score(X,ref):
    f = forms(X)
    if f is None: return 20.
    F,a,o,d = f
    H,_,_ = candidates(F,o,ref)
    try: return geometry(H,d,a)
    except QhullError: return 20.

def walk(X,ref,N,sigma):
    y = score(X,ref)
    best = (y,X.copy(),ref.copy())
    for k in range(N):
        s = sigma*(1-k/N)**1.4+.000035
        Y = X.copy()
        q = rng.integers(10)
        if q<4:
            j = rng.choice(20,size=rng.choice([1,1,2,3,5]),replace=False)
            Y[j] += s*rng.normal(size=len(j))
        elif q<6:
            # Coupled deformation of the two neighboring daughter triangles.
            P = Y[:18].reshape(3,3,2)
            move = s*rng.normal(size=2)
            j = rng.integers(3)
            P[1,j] += move
            P[2,np.argmin(np.linalg.norm(P[2]-P[1,j]+move,axis=1))] += move
        elif q<8:
            j = rng.integers(3)
            Y[6*j:6*j+6] += np.tile(s*rng.normal(size=2),3)
        else:
            Y[18:] += s*rng.normal(size=2)
        r = ref
        if rng.random()<.12:
            Y = X
            r = ref.copy()
            j = rng.integers(4)
            r[j] += rng.normal(size=3)*s*1.8
        z = score(Y,r)
        if z < best[0]: best = (z,Y.copy(),r.copy())
        if z<=y or np.log(rng.random()) < (y-z)/(.002*s):
            y,X,ref = z,Y,r
    return best

pool=[]
for k in range(120):
    if clock()-start>157: break
    delta = 10**rng.uniform(-2.9,-.35)
    X = initial(k%3,rng.uniform(.13,.87))+delta*rng.normal(size=20)
    ref = T+delta*rng.normal(size=(4,3))
    pool.append(walk(X,ref,420,max(.014,delta)))
pool.sort(key=lambda t:t[0])
print("free triangle starts",len(pool),"best/median first-pass relative screens",
      pool[0][0],np.median([r[0] for r in pool]))
elite = pool[:min(12,len(pool))].copy()
for k in range(200):
    if clock()-start>237: break
    j=k%len(elite)
    _,X,ref=elite[j]
    r=walk(X,ref,350,[.012,.003,.0008][(k//len(elite))%3])
    if r[0]<elite[j][0]: elite[j]=r

def refine(X,ref):
    F,a,o,d=forms(X)
    H,n,ok=candidates(F,o,ref)
    z=geometry(H,d,a)
    for itn in range(3):
        for j in rng.permutation(27):
            opts=n[j,ok[j]]
            opts=opts[np.unique(opts.round(9),axis=0,return_index=True)[1]]
            save=H[j].copy()
            for u in opts:
                H[j]=u
                try: t=geometry(H,d,a)
                except QhullError: continue
                if t<z: z,save=t,u.copy()
            H[j]=save
    return geometry(H,d,a,True)[:2]

results=[]
for z,X,ref in elite+pool[:6]:
    zz,rel=refine(X,ref)
    results.append((zz,rel,z,X,ref))
for subset in [results,[r for r in results if min(r[1])>.05]]:
    if subset:
        zz,rel,z,X,ref=min(subset,key=lambda r:r[0])
        print("best refined relative screen",zz,"before",z,"shares",rel.tolist(),
              "triangles",X[:18].reshape(3,3,2).round(8).tolist(),"shear",X[18:].tolist(),
              "reference",ref.round(8).tolist())
```
