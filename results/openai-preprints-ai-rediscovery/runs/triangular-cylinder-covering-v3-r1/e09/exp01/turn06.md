```python
import itertools as it
import time
from functools import lru_cache
import numpy as np
from scipy.spatial import ConvexHull, QhullError

# Perturb the positive-area equality family obtained by splitting ONE of the
# matching base triangles into two triangles. The two daughter axes start
# parallel but may tilt independently. Include all three choices of split vertex.
rng = np.random.default_rng(942088)
start = time.monotonic()
T = np.array([[1.,0,1],[-1.,0,1],[0,1,-1],[0,-1,-1]])
TV = np.c_[T,np.ones(4)]
lam = np.linalg.inv(TV).T
orig = -lam
trip = np.array(list(it.product(range(3),repeat=3)))
pairs = np.array(list(it.combinations(range(7),2)))
box = np.r_[np.eye(3),-np.eye(3)]
@lru_cache(None)
def comb(n,k): return np.array(list(it.combinations(range(n),k)))

def vertices(H):
    I = comb(len(H),3)
    M = H[I,:3]
    ok = abs(np.linalg.det(M))>2e-10*np.prod(np.linalg.norm(M,axis=2),axis=1)
    if not ok.any(): raise ValueError()
    v = np.linalg.solve(M[ok],-H[I[ok],3,None])[:,:,0]
    v = v[(v@H[:,:3].T+H[:,3]<=1e-10*np.linalg.norm(H,axis=1)).all(axis=1)]
    if not len(v): raise ValueError()
    return v[np.unique(v.round(11),axis=0,return_index=True)[1]]

def faces(P):
    S=P[ConvexHull(P).simplices]
    return np.cross(S[:,1]-S[:,0],S[:,2]-S[:,0])/2

def bright(f,d): return abs(d@f.T).sum(axis=-1)/2
FT=faces(T)
def enclosing(P,d):
    e=np.cross(d,np.eye(3)[abs(d).argmin()])
    e/=np.linalg.norm(e)
    U=np.stack([e,np.cross(d,e)])
    p=P@U.T
    eq=ConvexHull(p).equations
    phi=np.arctan2(eq[:,1],eq[:,0])
    # Besides flush edges include normals through a vertex for which the
    # midpoint of the side between two flush lines is that vertex.
    n=eq[:,:2]
    off=-eq[:,2]
    i,j=comb(len(n),2).T
    X=n[i,0]*n[j,1]-n[i,1]*n[j,0]
    ii=abs(X)>1e-7
    i,j,X=i[ii],j[ii],X[ii]
    corners=np.c_[off[i]*n[j,1]-off[j]*n[i,1],n[i,0]*off[j]-n[j,0]*off[i]]/X[:,None]
    # In coordinates based at that corner the intercepts on its two rays are
    # twice the coordinates of the prescribed midpoint. The third normal is
    # proportional to n_i/slack_i(midpoint)+n_j/slack_j(midpoint), negated.
    sl=off[None,:]-p@n.T
    ni=-(n[i][None,:,:]*sl[:,j,None]+n[j][None,:,:]*sl[:,i,None])
    use=(sl[:,i]>1e-8)&(sl[:,j]>1e-8)
    ni=ni[use]
    # Try all three-flush triples and all optimal two-flush/midpoint triples
    # directly, avoiding cubic enumeration in the enlarged list of normals.
    b=off+2e-12
    a1,a2,a3=comb(len(n),3).T
    N=np.stack([n[a1],n[a2],n[a3]],axis=1)
    B=np.stack([b[a1],b[a2],b[a3]],axis=1)
    if len(ni):
        ni/=np.linalg.norm(ni,axis=1)[:,None]
        k=np.nonzero(use)[1]
        N=np.concatenate([N,np.stack([n[i[k]],n[j[k]],ni],axis=1)])
        B=np.concatenate([B,np.stack([b[i[k]],b[j[k]],(p@ni.T).max(axis=0)+2e-12],axis=1)])
    cross=N[:,:,0]*np.roll(N[:,:,1],-1,axis=1)-N[:,:,1]*np.roll(N[:,:,0],-1,axis=1)
    sig=np.sign(cross[:,0])
    cross=cross*sig[:,None]
    good=cross.min(axis=1)>1e-8
    if not good.any(): raise ValueError()
    cross,N,B=cross[good],N[good],B[good]
    areas=(B*np.roll(cross,-1,axis=1)).sum(axis=1)**2/(2*cross.prod(axis=1))
    k=areas.argmin()
    return areas[k],np.c_[N[k]@U,-B[k]]

def menu(H,target,delta):
    P=vertices(H)
    F=faces(P)
    i,j=comb(len(H),2).T
    D=np.cross(H[i,:3],H[j,:3])
    D=D[np.linalg.norm(D,axis=1)>1e-8*np.linalg.norm(H[i,:3],axis=1)*np.linalg.norm(H[j,:3],axis=1)]
    D=np.vstack([D,target,target+delta*rng.normal(size=3)])
    D/=np.linalg.norm(D,axis=1)[:,None]
    D*=np.sign(D[np.arange(len(D)),abs(D).argmax(axis=1)])[:,None]
    D=D[np.unique(D.round(10),axis=0,return_index=True)[1]]
    ord=np.argsort(bright(F,D)/bright(FT,D))
    opts=[]
    for d in D[ord[:5]]:
        try: a,h=enclosing(P,d)
        except (ValueError,QhullError): continue
        opts.append((a/bright(FT,d),a,d,h))
    return sorted(opts,key=lambda x:x[0])

def separators(F):
    L=np.stack([F[k,trip[:,k],:] for k in range(3)],axis=2)
    M=np.concatenate([TV@L,np.tile(-np.eye(3),(27,1,1))],axis=1)
    W=np.cross(M[:,pairs[:,0]],M[:,pairs[:,1]])
    W*=np.sign(W.sum(axis=2,keepdims=True))
    sums=W.sum(axis=2)
    W/=np.maximum(sums[:,:,None],1e-25)
    valid=(sums>1e-15)&((W@M.transpose(0,2,1)).max(axis=2)<2e-9)
    W=np.maximum(W,0.)
    h=W@L.transpose(0,2,1)
    omit=(valid & (np.linalg.norm(h[:,:,:3],axis=2)<1e-10) & (h[:,:,3]<=1e-10)).any(axis=1)
    h,valid=h[~omit],valid[~omit]
    valid &= h[:,:,3]<-1e-12
    if not valid.any(axis=1).all(): raise ValueError()
    n=h[:,:,:3]/np.maximum(-h[:,:,3,None],1e-20)
    n[~valid]=0.
    return n,valid

def expanded(n,g,d,a):
    # Optimize the bottleneck by exposing points with large leverage for the
    # current three coordinate shadows, then coordinate ascent over separators.
    rows=np.arange(len(n))
    def evalH(H):
        eq=ConvexHull(np.vstack([H,box/6])).equations
        P=-eq[:,:3]/eq[:,3,None]
        rel=a/bright(faces(P),d)
        return 2*rel.sum(),rel,P
    probe=rng.normal(size=(4,3))
    probe=np.vstack([probe,-probe])
    cand=[n.sum(axis=1)/g.sum(axis=1)[:,None]]
    cand += [n[rows,np.argmin(np.where(g,n@v,np.inf),axis=1)] for v in probe]
    scored=[evalH(H)[0] for H in cand]
    k=np.argmin(scored)
    val,H=scored[k],cand[k].copy()
    for j in rng.permutation(len(n)):
        save=H[j].copy()
        vs=n[j,g[j]]
        vs=vs[np.unique(vs.round(9),axis=0,return_index=True)[1]]
        choices=[save]
        for v in vs:
            H[j]=v
            z=evalH(H)[0]
            if z<val:
                val,choices=z,[v.copy()]
        H[j]=choices[0]
    return evalH(H)[:2]

rows=[[],[],[]]
for k in range(5500):
    if time.monotonic()-start>246: break
    mode=k%3
    split=rng.uniform(.09,.91)
    delta=10**rng.uniform(-3.3,-.25)
    # S is the cap-separating form. J cuts the upper triangle in (y,z)
    # through vertex mode and an interior point of its opposite edge.
    S=np.array([0.,0,1,0])+delta*rng.normal(size=4)
    V=np.array([[0.,1.],[-.5,0.],[.5,0.]])
    u=V[mode]
    v=split*V[(mode+1)%3]+(1-split)*V[(mode+2)%3]
    g=(u-v)[::-1]*[1,-1]
    J=np.r_[0.,g,-g@u]+delta*rng.normal(size=4)
    cells=[np.vstack([orig,S]),np.vstack([orig,-S,J]),np.vstack([orig,-S,-J])]
    try:
        opts=[menu(h,np.eye(3)[int(i==0)],delta) for i,h in enumerate(cells)]
        if not all(opts): continue
        best=np.inf
        for tr in range(2):
            O=[o[0] if tr==0 else o[rng.integers(0,min(3,len(o)))] for o in opts]
            d=np.stack([z[2] for z in O])
            if abs(np.linalg.det(d))<1e-8: continue
            a=np.array([z[1] for z in O])
            n,g=separators(np.stack([z[3] for z in O]))
            s,shares=expanded(n,g,d,a)
            if s<best:
                best,rec=s,(s,k,delta,split,shares,2*sum(z[0] for z in O),S,J,d)
        if np.isfinite(best): rows[mode].append(rec)
    except (ValueError,QhullError): continue
for mode,R in enumerate(rows):
    if not R: continue
    a=np.array([[r[0],r[5]] for r in R])
    print("split vertex",mode,"cases",len(R),"min [expanded, seed]",a.min(axis=0),
          "count below .999999",(a<.999999).sum(axis=0))
    for group in [R,[r for r in R if min(r[4])>.05]]:
        if not group: continue
        s,k,delta,split,shares,seed,S,J,d=min(group,key=lambda r:r[0])
        print("  ratio",s,"k",k,"perturbation, split",delta,split,"relative shares",shares,
              "seed",seed,"planes",S.round(7),J.round(7),"axes",d.round(7).tolist())
```
