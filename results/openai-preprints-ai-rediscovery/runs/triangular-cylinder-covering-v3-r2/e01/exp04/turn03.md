```python
import numpy as np
from itertools import product, permutations, combinations
from functools import reduce
from math import gcd
from scipy.optimize import linprog

# Strengthen the cell-weight test: give each cell a constant volume density.
# Bounding its integral on EVERY line would certify all mesh refinements.
# This exploratory LP uses sampled lines (necessary constraints only).
V = np.array([(0,0,0),(0,1,1),(1,0,1),(1,1,0)], dtype=float)
def subdivision(n):
    P, orb, volumes = [], [], []
    labels = {}
    for k in product(range(n),repeat=4):
        m = n-sum(k)
        if m not in (1,2,3):
            continue
        verts = [np.array(k)+np.isin(range(4),I) for I in combinations(range(4),m)]
        octa = m==2
        for j,b in (product(range(4),range(2)) if octa else [(0,0)]):
            vs = ([np.array(k)+0.5]+[v for v in verts if v[j]==k[j]+b]
                  if octa else verts)
            key = (tuple(sorted(k)),m,k[j],b) if octa else (tuple(sorted(k)),m)
            orb.append(labels.setdefault(key,len(labels)))
            P.append(np.array(vs)@V/n)
            volumes.append((0.5 if octa else 1)/(3*n**3))
    return np.array(P), np.array(orb), np.bincount(orb,weights=volumes),labels

def setup(n,dirs):
    P,orb,vol,labels=subdivision(n)
    # lambda_i(t)=a_i + t*b_i along a line in a tetra cell
    inv=np.linalg.inv(np.concatenate((P,np.ones((*P.shape[:2],1))),axis=2))
    As=[]
    for d in dirs:
        d=np.array(d)
        axis=d/np.linalg.norm(d)
        edges=[(d[0]*P[:,:,1]-d[1]*P[:,:,0]),(d[0]*P[:,:,2]-d[2]*P[:,:,0])]
        Y,Z=edges
        rng=np.random.default_rng(20261203)
        # Rays around mesh vertices, pairwise edge intersections, random bases.
        YZ=np.round(np.stack((Y,Z),axis=-1)*2*n).astype(int)
        E=np.unique(np.sort(np.array([[t[i],t[j]] for t in YZ
                                      for i,j in combinations(range(4),2)]).view(
                                      dtype=[("x","i8"),("y","i8")]),axis=1).view(int).reshape(-1,4),axis=0)
        pts=set(map(tuple,YZ.reshape(-1,2)))
        def cross(x,y): return x[...,0]*y[...,1]-x[...,1]*y[...,0]
        for i,e in enumerate(E):
            f=E[:i]
            p,r=e[:2],e[2:]-e[:2]
            q,s=f[:,:2],f[:,2:]-f[:,:2]
            det=cross(r,s)
            t=cross(q-p,s); u=cross(q-p,r)
            use=(t*det>0)&(u*det>0)&(t*det<det*det)&(u*det<det*det)
            for lam in np.unique(t[use]/det[use]):
                pts.add(tuple(np.round(p+lam*r,10)))
        pts=np.array(list(pts))/(2*n)
        angles=np.arange(12)*np.pi/6+0.009
        sample=np.concatenate([pts+1e-7*np.array([np.cos(v),np.sin(v)]) for v in angles])
        ray=np.array([0,*axis[1:],0])
        b=np.einsum("i,kij->kj",np.r_[axis,0],inv)
        rows=[]
        for pp in np.array_split(sample,max(1,len(sample)//100)):
            o=np.column_stack((np.zeros(len(pp)),pp/d[0],np.ones(len(pp))))
            a=np.einsum("si,kij->skj",o,inv)
            quot=-a/np.where(np.abs(b)<1e-12,1,b)
            lo=np.max(np.where(b>1e-12,quot,-np.inf),axis=2)
            hi=np.min(np.where(b< -1e-12,quot,np.inf),axis=2)
            lengths=np.where(np.any((np.abs(b)<1e-12)&(a<0),axis=2),0,np.maximum(0,hi-lo))
            rows.extend(np.stack([lengths[:,orb==j].sum(axis=1) for j in range(len(vol))],axis=1))
        A=np.unique(np.round(rows,6),axis=0)
        As.append(A)
    return As,vol,labels

dirs=[(1,1,0),(1,0,0),(1,1,1),(2,1,0),(2,1,1),(2,2,1),(3,2,1)]
for n in [2,4,6]:
    As,v,labels=setup(n,dirs)
    for k in [1,2,3,len(dirs)]:
        A=np.vstack(As[:k])
        r=linprog(-v,A_ub=A,b_ub=np.ones(len(A)),method='highs')
        assert r.success
        print("n, direction classes, sampled optimum / threshold:",n,k,round(-r.fun*8**0.5,8),flush=True)
        if k==len(dirs):
            print("density sqrt(2)*rho:",[(key,round(r.x[i]*2**0.5,4)) for key,i in labels.items()],flush=True)
```
