```python
import itertools as it
import time
import numpy as np
from scipy.spatial import ConvexHull, QhullError
from scipy.optimize import minimize_scalar

# Search genuinely three-base covers without requiring a previously covered
# tetrahedron. Impose cyclic symmetry on the triangles AND separator choices.
# Then every feasible body has three identical coordinate shadow areas h.
# Its first screen is 6*area(triangle)/h; the Gram optimization is just 1D.
rng = np.random.default_rng(832047)
start = time.monotonic()
reps = np.array([t for t in it.product(range(3), repeat=3)
                 if t < t[1:]+t[:1] and t < t[2:]+t[:2]])
assert len(reps) == 8
slab = np.array([[1.,1,1],[-1.,-1,-1]])/3

def triangle(theta):
    # In u=(y+z)/2, v=(y-z)/2, normalize the diagonal intercepts to (+-1,0).
    # Lone vertex (s,l); other vertices are continuations of the two segments
    # to the intercepts, by positive factors p,q. Up to reflections, this
    # parametrizes every triangle meeting the diagonal in its interior.
    s = theta[0]
    l,p,q = np.exp(theta[1:])
    den = p+q+2*p*q
    a = np.array([-1.,1.,(p-q)/den])
    b = np.array([(1+s)/l,(1-s)/l,(-2-p-q+(q-p)*s)/(den*l)])
    n,m = (a+b)/2,(a-b)/2
    L = np.zeros((8,3,3))
    for k in range(3):
        L[:,k,(k+1)%3] = n[reps[:,k]]
        L[:,k,(k+2)%3] = m[reps[:,k]]
    return L,2*l*(1+p)*(1+q)

def planes(L,W):
    R = np.einsum('ij,ijk->ik',W,L)
    # For single-side-index triples the cyclic mean is obligatory by
    # symmetrization. The third such inequality follows from the other two.
    return np.vstack([slab,R,np.roll(R,1,axis=1),np.roll(R,2,axis=1)])

def body(H):
    dual = ConvexHull(H)
    eq = dual.equations
    if eq[:,3].max() >= -1e-12: raise ValueError("unresolved boundedness")
    return -eq[:,:3]/eq[:,3,None]

def score(L,A,W):
    try:
        P = body(planes(L,W))
        return 6*A/ConvexHull(P[:,1:]).volume
    except (QhullError,ValueError):
        return np.inf

def seedweights(L):
    # Pick nearest admissible separator normal to the origin for an
    # axially anisotropic metric. Include boundary solutions exactly.
    D = L+(10**rng.uniform(-1.6,1.6)-1)*L.mean(axis=2,keepdims=True)
    W = []
    for X in D:
        cand = list(np.eye(3))
        for i,j in it.combinations(range(3),2):
            v = X[j]-X[i]
            t = np.clip(-v@X[i]/max(v@v,1e-30),0.,1.)
            cand.append((1-t)*np.eye(3)[i]+t*np.eye(3)[j])
        a,b = np.linalg.lstsq((X[1:]-X[0]).T,-X[0],rcond=None)[0]
        if min(a,b,1-a-b)>=0:
            cand.append(np.array([1-a-b,a,b]))
        cand=np.array(cand)
        W.append(cand[np.argmin(np.sum((cand@X)**2,axis=1))])
    return np.array(W)

def project(w):
    s = np.sort(w,axis=1)[:,::-1]
    d = (s.cumsum(axis=1)-1)/[1.,2.,3.]
    i = (s>d).sum(axis=1)-1
    return np.maximum(w-d[np.arange(len(w)),i,None],0.)

def walk(theta,W,steps,scale):
    L,A = triangle(theta)
    val = score(L,A,W)
    best = (val,theta.copy(),W.copy())
    for k in range(steps):
        T = scale*(1-k/steps)**1.3+.003
        th,w,M,a = theta,W,L,A
        if rng.random()<.30:
            j = rng.choice(4,size=rng.choice([1,1,2,4]),replace=False)
            th = theta.copy()
            th[j] += T*rng.normal(size=len(j))*np.where(j==0,1+abs(theta[0])/3,1)
            th = np.clip(th,[-18,-4.8,-5.5,-5.5],[18,4.8,5.5,5.5])
            M,a = triangle(th)
        else:
            j = rng.choice(8,size=rng.choice([1,1,1,2,3,8]),replace=False)
            w = W.copy()
            if rng.random()<.12:
                target = rng.dirichlet([.25]*3,size=len(j))
                w[j] += rng.random()*(target-w[j])
            else:
                w[j] = project(w[j]+rng.normal(size=(len(j),3))*T)
        v = score(M,a,w)
        if v < best[0]:
            best=(v,th.copy(),w.copy())
        if v <= val or (np.isfinite(v) and np.log(rng.random()) < (val-v)/(.0008*T)):
            theta,W,L,A,val = th,w,M,a,v
    return best

def physical(theta,W):
    L,A=triangle(theta)
    H=planes(L,W)
    P=body(H)
    F=P[ConvexHull(P).simplices]
    N=np.cross(F[:,1]-F[:,0],F[:,2]-F[:,0])/2
    i,j=np.triu_indices(len(H),1)
    v=np.cross(H[i],H[j])
    v=v[np.linalg.norm(v,axis=1)>1e-12*np.linalg.norm(H[i],axis=1)*np.linalg.norm(H[j],axis=1)]
    v/= (abs(v@N.T).sum(axis=1)/2)[:,None]
    intercept=(v*v).sum(axis=1)
    slope=v.sum(axis=1)**2-intercept
    # Average the three cyclic conjugates of any unit-diagonal feasible G.
    # This preserves feasibility and gives the single off-diagonal rho.
    def radius(rho): return (intercept+rho*slope).max()
    r=minimize_scalar(radius,bounds=(-.5,1.),method='bounded',options={'xatol':1e-13})
    rad,rho=min((radius(t),t) for t in [-.5,0.,1.,r.x])
    return 6*A*np.sqrt(rad),rho

pool=[]
for i in range(100):
    if time.monotonic()-start>145: break
    theta=np.r_[rng.uniform(-3,3),rng.uniform(-2.2,2.2,3)]
    L,A=triangle(theta)
    W=seedweights(L) if i%4!=3 else rng.dirichlet([.45]*3,size=8)
    pool.append(walk(theta,W,650,.6))
pool.sort(key=lambda t:t[0])
print("cyclic starts",len(pool),"best/median first-pass relative screen",
      pool[0][0],np.median([r[0] for r in pool]))
elite=pool[:12].copy()
for i in range(70):
    if time.monotonic()-start>235: break
    j=i%len(elite)
    _,theta,W=elite[j]
    r=walk(theta,W,600,[.25,.13,.06][(i//len(elite))%3])
    if r[0]<elite[j][0]: elite[j]=r
tested=[]
for val,theta,W in elite+pool[:20]:
    phys,rho=physical(theta,W)
    tested.append((phys,rho,val,theta,W))
print("lowest relative screen",min(r[2] for r in tested))
phys,rho,val,theta,W=min(tested,key=lambda r:r[0])
print("best physical 2*cost/minShadow",phys,"rho",rho,"relative screen",val)
print("s,l,p,q",np.r_[theta[0],np.exp(theta[1:])].tolist())
print("separator weights, orbit order",reps.tolist(),np.round(W,10).tolist())
```
