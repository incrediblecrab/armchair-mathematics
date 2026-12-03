```python
import itertools as it
import numpy as np
from scipy.spatial import ConvexHull, HalfspaceIntersection, QhullError

# Seed all three triangles from a partition by the largest of three affine
# scores. Unlike two edge caps, a cell can have two independent cut faces.
rng = np.random.default_rng(706193)
T = np.vstack([np.zeros(3), np.eye(3)]) - .25
TV = np.c_[T, np.ones(4)]
lam = np.linalg.inv(TV).T
ix = np.array(list(it.combinations(range(6), 3)))
ij = np.array(list(it.combinations(range(7), 2)))
trip = np.array(list(it.product(range(3), repeat=3)))
box = np.r_[np.eye(3), -np.eye(3)]
F0 = ConvexHull(T)
F0A = np.cross(T[F0.simplices[:,1]]-T[F0.simplices[:,0]],
               T[F0.simplices[:,2]]-T[F0.simplices[:,0]]) / 2
def bright(A,d):
    return abs(d @ A.T).sum(axis=-1)/2

def cell(H):
    M = H[ix,:3]
    ok = abs(np.linalg.det(M)) > 1e-10*np.prod(np.linalg.norm(M,axis=2),axis=1)
    if not ok.any(): return
    P = np.linalg.solve(M[ok], -H[ix[ok],3,None])[:,:,0]
    P = P[(P@H[:,:3].T+H[:,3] <= 1e-10*np.linalg.norm(H,axis=1)).all(axis=1)]
    if not len(P): return
    P = P[np.unique(P.round(11),axis=0,return_index=True)[1]]
    if len(P)<4: return
    h = ConvexHull(P)
    f = P[h.simplices]
    A = np.cross(f[:,1]-f[:,0],f[:,2]-f[:,0])/2
    i,j = np.triu_indices(6,1)
    d = np.cross(H[i,:3],H[j,:3])
    d = d[np.linalg.norm(d,axis=1)>1e-10*np.linalg.norm(H[i,:3],axis=1)*np.linalg.norm(H[j,:3],axis=1)]
    d /= np.linalg.norm(d,axis=1)[:,None]
    d *= np.sign(d[np.arange(len(d)),abs(d).argmax(axis=1)])[:,None]
    d = d[np.unique(d.round(9),axis=0,return_index=True)[1]]
    rel = bright(A,d)/bright(F0A,d)
    order = np.argsort(rel)
    return P, d[order], rel[order]

def enclosing(P,d):
    e = np.cross(d,np.eye(3)[abs(d).argmin()])
    e /= np.linalg.norm(e)
    U = np.stack([e,np.cross(d,e)])
    p = P@U.T
    N = ConvexHull(p).equations[:,:2]
    ang = np.unique(np.round(np.r_[np.arctan2(N[:,1],N[:,0]),
                                     np.arange(-8,8)*np.pi/8],12))
    n = np.c_[np.cos(ang),np.sin(ang)]
    b = (p@n.T).max(axis=0)+1e-11
    i,j,k = comb(len(n)).T
    X = n[:,0,None]*n[:,1]-n[:,1,None]*n[:,0]
    x,y,z = X[i,j],X[j,k],X[k,i]
    ok = np.minimum.reduce([x,y,z])>1e-7
    i,j,k,x,y,z = [v[ok] for v in (i,j,k,x,y,z)]
    area = (b[i]*y+b[j]*z+b[k]*x)**2/(2*x*y*z)
    l = area.argmin()
    a = [i[l],j[l],k[l]]
    return area[l],np.c_[n[a]@U,-b[a]]
from functools import lru_cache
@lru_cache(None)
def comb(n): return np.array(list(it.combinations(range(n),3)))

def separators(F):
    L = np.stack([F[i,trip[:,i],:] for i in range(3)],axis=2)
    M = np.concatenate([TV@L,np.tile(-np.eye(3),(27,1,1))],axis=1)
    W = np.cross(M[:,ij[:,0]],M[:,ij[:,1]])
    W *= np.sign(W.sum(axis=2,keepdims=True))
    sums = W.sum(axis=2)
    W /= np.maximum(sums[:,:,None],1e-15)
    good = (sums>1e-13) & ((W@M.transpose(0,2,1)).max(axis=2)<1e-9)
    if not good.any(axis=1).all(): return
    W = np.maximum(0,W)
    h = W@L.transpose(0,2,1)
    omit = (good & (np.linalg.norm(h[:,:,:3],axis=2)<1e-8) & (h[:,:,3]<1e-9)).any(axis=1)
    good = good[~omit] & (h[~omit,:,3]<-1e-12)
    if not good.any(axis=1).all(): return
    return h[~omit]/np.maximum(-h[~omit,:,3,None],1e-12),good

def expanded(h,g,d,areas):
    # Besides averaging, expose an extreme expansion toward a point or edge.
    probe = rng.normal(size=3)
    weights = [g,g*rng.exponential(size=g.shape)**4]
    for v in [probe,-probe]:
        idx = np.argmin(np.where(g,h[:,:,:3]@v,np.inf),axis=1)
        w = np.zeros_like(g)
        w[np.arange(len(g)),idx]=True
        weights.append(w)
    best = np.inf
    for w in weights:
        H = (h*w[:,:,None]).sum(axis=1)
        H = np.vstack([H,np.c_[box,-4*np.ones(6)]])
        P = HalfspaceIntersection(H,np.zeros(3)).intersections
        f = P[ConvexHull(P).simplices]
        A = np.cross(f[:,1]-f[:,0],f[:,2]-f[:,0])/2
        best = min(best,(2*areas/bright(A,d)).sum())
    return best

rows = [[],[],[]]
for k in range(2400):
    mode = k%3
    if mode==0:
        # Distinct cells own vertices in a 2:1:1 pattern.
        s = -10**rng.uniform(-1,1,(3,4))
        s[[0,0,1,2],np.arange(4)] = 0
    elif mode==1:
        s = rng.normal(size=(3,4))
    else:
        split = rng.uniform(.32,.68)
        delta = 10**rng.uniform(-2.2,-.25)
        l = np.array([1.,1,0,0])-split
        s = np.stack([l,-l,rng.uniform(-.9,.9)*l+delta*rng.normal(size=4)])
        s[:2] += delta*rng.normal(size=(2,4))
    forms = s@lam
    try:
        cells = [cell(np.vstack([-lam,[forms[j]-forms[i] for j in range(3) if j!=i]]))
                 for i in range(3)]
        if any(c is None for c in cells): continue
        full = 2*sum(c[2][0] for c in cells)
        choices = []
        for P,D,rat in cells:
            opts = []
            for d0 in D[:3]:
                for d in [d0, d0+rng.normal(size=3)*10**rng.uniform(-2.8,-1.2)]:
                    d = d/np.linalg.norm(d)
                    a,f = enclosing(P,d)
                    opts.append((a/bright(F0A,d),d,a,f))
            choices.append(sorted(opts,key=lambda x:x[0]))
        best = np.inf
        for trial in range(2):
            opt = [q[0] if trial==0 else q[rng.integers(0,4)] for q in choices]
            d = np.stack([o[1] for o in opt])
            if abs(np.linalg.det(d))<1e-6: continue
            areas = np.array([o[2] for o in opt])
            sep = separators(np.stack([o[3] for o in opt]))
            if sep is None: continue
            val = expanded(*sep,d,areas)
            if val<best:
                best = val
                seedtri = 2*sum(o[0] for o in opt)
                shares = [o[0] for o in opt]
        if best<np.inf:
            rows[mode].append((best,k,full,seedtri,shares,s))
    except QhullError:
        continue
for mode,R in enumerate(rows):
    if not R: continue
    a = np.array([[r[0],r[2],r[3]] for r in R])
    print("mode",mode,"scored",len(R),"min [expanded triangles, seed full projections, seed triangles]",
          a.min(axis=0),"below .999999",(a<.999999).sum(axis=0))
    for group in [R,[r for r in R if min(r[4])>.05]]:
        if not group: continue
        b,k,full,seed,shares,s = min(group,key=lambda r:r[0])
        print("  best",b,"k",k,"seed ratios",full,seed,"relative components",np.round(shares,7),
              "scores at vertices",s.round(6).tolist())
```
