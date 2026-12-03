```python
import itertools as it
import numpy as np
from scipy.spatial import ConvexHull, QhullError

# Screen truncated reference bodies without guessing transverse slopes.
# R = closure of the part missed by the first two cap triangles.
# The best relative price of its full projection is min_d h_R(d)/h_Q(d).
# This minimum is attained on a cross product of two facet normals of R:
# on each pointed sign cone of h_R, h_Q is convex and h_R is linear.
# This is a lower bound before enclosing that projection in a triangle.
rng = np.random.default_rng(59183)
T = np.array([[1.,0,1],[-1.,0,1],[0,1,-1],[0,-1,-1]])
TV = np.column_stack((T,np.ones(4)))
lam = np.linalg.inv(TV).T
one = np.array([0.,0,0,1.])
IX = {n: np.array(list(it.combinations(range(n),3))) for n in range(4,11)}

def vertices(H):
    I = IX[len(H)]
    M = H[I,:3]
    det = np.linalg.det(M)
    ok = abs(det)>1e-10*np.prod(np.linalg.norm(M,axis=2),axis=1)
    if not ok.any(): return np.empty((0,3))
    v = np.linalg.solve(M[ok],-H[I[ok],3,None])[:,:,0]
    v = v[(v@H[:,:3].T+H[:,3] <= 3e-10*np.linalg.norm(H,axis=1)).all(axis=1)]
    if not len(v): return v
    return v[np.unique(v.round(10),axis=0,return_index=True)[1]]

def facevec(P):
    h = ConvexHull(P)
    f = P[h.simplices]
    a = np.cross(f[:,1]-f[:,0],f[:,2]-f[:,0])/2
    w = np.linalg.norm(a,axis=1)
    a = h.equations[:,:3]
    a *= np.where(a[np.arange(len(a)),abs(a).argmax(axis=1)]<0,-1,1)[:,None]
    _,first,ind = np.unique(a.round(8),axis=0,return_index=True,return_inverse=True)
    return a[first]*np.bincount(ind,weights=w)[:,None]

def evalbody(t,H):
    A = lam[2]/t[0]+lam[3]/t[1]-one
    B = lam[0]/t[2]+lam[1]/t[3]-one
    P = vertices(H)
    R = vertices(np.vstack((H,-A,-B)))
    if len(P)<4 or len(R)<4: return
    try:
        N = facevec(P)
        M = facevec(R)
    except QhullError:
        return
    a,b = np.triu_indices(len(M),1)
    v = np.cross(M[a],M[b])
    v = v[np.linalg.norm(v,axis=1) > 1e-10*np.linalg.norm(M[a],axis=1)*np.linalg.norm(M[b],axis=1)]
    if not len(v): return
    v /= np.linalg.norm(v,axis=1)[:,None]
    price = abs(v@M.T).sum(axis=1)/abs(v@N.T).sum(axis=1)
    j = price.argmin()
    h = abs(N).sum(axis=0)/2
    caps = []
    for z,dim in [(A,[1,2]),(B,[0,2])]:
        p = vertices(np.vstack((H,z)))[:,dim]
        if len(p)<3: return
        try: caps.append(ConvexHull(p).volume)
        except QhullError: return
    tc = 2*t[:2].prod()/h[0]+2*t[2:].prod()/h[1]
    clipped = np.array(caps)/h[:2]
    return np.r_[2*(tc+price[j]),2*(clipped.sum()+price[j]),clipped,price[j],v[j]]

bags = [[] for _ in range(4)]
for k in range(16000):
    m = k%4
    near = rng.random()<.54
    if near:
        split = rng.uniform(.38,.62)
        delta = 10**rng.uniform(-2.2,-.32)
        t = np.clip(np.array([split]*2+[1-split]*2)+delta*rng.uniform(-1,.8,4),.045,.955)
    else:
        t = rng.uniform(.10,.86,4)
    H = -lam.copy()
    cuts = []
    for j in range(m):
        # Specify a new plane by its values at the four tetrahedron vertices.
        miss = rng.choice([1,1,1,2,2,3])
        perm = rng.permutation(4)
        w = -(10**rng.uniform(-.7,.45,4))
        w[perm[:miss]] = 10**rng.uniform(-2 if near else -.9,.4,miss)
        w /= abs(w).max()
        H = np.vstack((H,w@lam))
        cuts.append(w.tolist())
    r = evalbody(t,H)
    if r is not None:
        bags[m].append((r,k,t,cuts))

for m,bag in enumerate(bags):
    if not bag: continue
    a = np.stack([r[0] for r in bag])
    print("cuts",m,"full residuals",len(a),"counts below .999999 (triangle caps, clipped caps)",
          (a[:,:2]<.999999).sum(axis=0),"minima",a[:,:2].min(axis=0))
    for j in range(2):
        r,k,t,c = bag[a[:,j].argmin()]
        print("  seed",k,"t",t.round(7),"cuts",np.round(c,6).tolist(),
              "ratios, clipped price components, optimal direction",r.round(8))
```
