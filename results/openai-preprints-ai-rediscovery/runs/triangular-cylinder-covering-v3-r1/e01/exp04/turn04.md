```python
import numpy as np
from itertools import permutations, combinations
from functools import lru_cache
from scipy.optimize import linprog
from fractions import Fraction

# A continuous LP dual: a probability density, constant on tetrahedral chambers,
# with bounded integrals on EVERY line of each of the nine directions. Use S4
# symmetry first. Minimize midpoint line capacity while keeping edge capacity 4.
def chambers(n):
    E=np.eye(4,dtype=int)
    verts=[]; ids={}; orbit=[]; volumes=[]
    perms=list(permutations(range(4)))
    for r in (1,2,3):
        if r==1: shapes=[2*E]
        if r==3: shapes=[2*(1-E)]
        if r==2:
            O=np.array([2*(E[i]+E[j]) for i,j in combinations(range(4),2)])
            shapes=[np.vstack([np.ones(4,dtype=int),O[O[:,i]==k]])
                    for i in range(4) for k in (0,2)]
        for a in range(n-r+1):
            for b in range(n-r-a+1):
                for c in range(n-r-a-b+1):
                    shift=2*np.array([a,b,c,n-r-a-b-c])
                    for shape in shapes:
                        V=shape+shift
                        key=min(tuple(sorted(tuple(row) for row in V[:,p])) for p in perms)
                        orbit.append(ids.setdefault(key,len(ids)))
                        verts.append(V/2)
                        volumes.append((.5 if r==2 else 1)/(6*n**3))
    return np.array(verts),np.array(orbit),np.bincount(orbit,volumes),list(ids)

def fibers(n,V,orbit,mid):
    # Work in coordinates (p,q,t) where d(x/n)/d(t/n) is a barycentric
    # edge or the difference of two opposite edge midpoints.
    X=V.transpose(2,0,1)
    p,q,t=((X[0]+X[1],X[0]+X[2],2*X[0]) if mid else (X[0],X[1],X[2]))
    A=np.stack([p,q,t,np.ones_like(p)],axis=1)
    inv=np.linalg.inv(A)
    slope=inv[:,:,2]
    faces=[]; points=[]
    for i in range(n):
        for j in range(n):
            square=np.array([[i,j],[i+1,j],[i+1,j+1],[i,j+1]])
            for k in range(4):
                face=np.array([square.mean(axis=0),square[k],square[(k+1)%4]])
                if not mid and face.mean(axis=0).sum()>n: continue
                faces.append(face)
                points.extend((face+face.mean(axis=0))/2)
    values=[]
    for x,y in points:
        bias=inv[:,:,0]*x+inv[:,:,1]*y+inv[:,:,3]
        valid=np.all((abs(slope)>1e-8)|(bias>=-1e-8),axis=1)
        with np.errstate(divide='ignore',invalid='ignore'):
            bounds=-bias/slope
        hi=np.min(np.where(slope < -1e-8,bounds,np.inf),axis=1)
        lo=np.max(np.where(slope > 1e-8,bounds,-np.inf),axis=1)
        lengths=np.where(valid,np.maximum(hi-lo,0),0)/n
        values.append(np.bincount(orbit,lengths))
    # Every projected chamber edge has slope 0,+1,-1 or infinity on the
    # square/diagonals arrangement. Extrapolate the affine chord lengths
    # to the three vertices separately for EACH open triangle.
    vals=np.array(values).reshape(-1,3,orbit.max()+1)
    H=(2*vals-vals.mean(axis=1,keepdims=True)).reshape(-1,orbit.max()+1)
    assert np.abs(2*n*H-np.round(2*n*H)).max()<1e-6
    return np.unique(np.rint(2*n*H).astype(int),axis=0)/(2*n)

for n in (2,3,4,5,6,8):
    V,o,vol,keys=chambers(n)
    E=fibers(n,V,o,False); M=fibers(n,V,o,True)
    U=np.block([[E,np.zeros((len(E),1))],[M,-np.ones((len(M),1))]])
    sol=linprog(np.r_[0*vol,1],A_ub=U,b_ub=np.r_[np.full(len(E),4),np.zeros(len(M))],
                A_eq=np.r_[vol,0][None,:],b_eq=[1],bounds=(0,None),method="highs")
    if not sol.success:
        print(n,sol.message); continue
    f=sol.x[:-1]; L=Fraction(float(sol.fun)).limit_denominator(100000)
    print("n",n,"orbits",len(f),"midpoint limit",L,
          "regular needs <=",round(4*np.sqrt(2),6))
    if n<=4:
        print("orbit reps (doubled lattice coordinates), densities")
        for key,z in zip(keys,f):
            print(key,Fraction(float(z)).limit_denominator(10000))
```
