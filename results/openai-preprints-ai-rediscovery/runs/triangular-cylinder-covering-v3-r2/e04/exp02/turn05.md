```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from itertools import product, combinations
from fractions import Fraction as F
from functools import reduce
from math import gcd
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Replace the pixel-cover restriction by a restriction on the dual density:
# constant on H intersected with each grid cube. Bases are now arbitrary.
V=np.array([(-24,0,0),(24,0,0),(0,-24,24),(0,24,24),(11,0,16),(0,11,8)],int)
def prim(a):
    return tuple(int(i)//reduce(gcd,map(int,a)) for i in a)
fac=set()
for a,b,c in combinations(V,3):
    u=np.cross(b-a,c-a)
    if not u.any(): continue
    z=(V-a)@u
    if z.min()<0<z.max(): continue
    if z.min()>=0: u=-u
    u=np.array(prim(u))
    fac.add((*u,int(a@u)))
N,h=np.array(sorted(fac))[:,:3],np.array(sorted(fac))[:,3]
D=np.array([v for v in product((-1,0,1),repeat=3) if any(v) and next(i for i in v if i)==1])
N2=np.array([(0,1152,1152),(0,384,-528),(1152,0,-1152),(72,-384,312),
             (72,384,-312),(384,0,528),(384,-72,312),(384,72,312)])
br=[F(int(z),4*24**2) for z in np.abs(D@N2.T).sum(1)]
four=[i for i,d in enumerate(D.tolist()) if d in ([1,0,0],[0,1,0],[1,0,-1],[0,1,1])]
# If z_j/n^(-1) is the voxel density, a d-line integral in parameter time is
# <= max of the sums of z_j on lattice rows j+Z d. Split n*time into integer
# and fractional parts; floor(p+(s+k)d)=floor(p+sd)+kd. Clipping only lowers it.
def setup(n,sub=12):
    J=np.array(list(product(range(-n,n),range(-n,n),range(n))))
    # occupancy lower bounds from fully contained subcubes, all integer arithmetic.
    lo=np.minimum(N,0).sum(1); hi=np.maximum(N,0).sum(1)
    J=J[(24*(J@N.T+lo)<n*h).all(1)]
    f=np.full(len(J),sub**3,dtype=np.int64)
    boundary=np.flatnonzero((24*(J@N.T+hi)>n*h).any(1))
    offsets=np.array(list(product(range(sub),repeat=3)))@N.T+hi
    slack=sub*(n*h-24*(J[boundary]@N.T))
    for i in range(0,len(boundary),32):
        f[boundary[i:i+32]]=(24*offsets[None,:,:]<=slack[i:i+32,None,:]).all(2).sum(1)
    J=J[f>0]; f=f[f>0]
    groups=[]
    for d in D:
        i=np.flatnonzero(d)[0]
        _,g=np.unique(J-J[:,i:i+1]*d,axis=0,return_inverse=True)
        groups.append(g)
    return J,f,groups

def pack(n,sub,data,axes,capacities,label):
    J,f,groups=data
    rows=[]; caps=[]; size=0
    for i in axes:
        g=groups[i]
        rows.extend(size+g)
        caps.extend([capacities[i]]*(1+int(g.max())))
        size=len(caps)
    A=coo_matrix((np.ones(len(rows)),(rows,np.tile(np.arange(len(J)),len(axes)))),
                 shape=(size,len(J))).tocsr()
    res=linprog(-f.astype(float)/sub**3,A_ub=A,b_ub=np.array(caps,float),bounds=(0,None),
                method="highs",options={"time_limit":36.})
    if not res.success:
        print(n,label,res.message,flush=True); return
    den=10**8
    Z=np.maximum(0,np.floor(den*res.x).astype(np.int64))
    scale=F(1)
    for i in axes:
        g=groups[i]
        loads=np.zeros(int(g.max())+1,np.int64); np.add.at(loads,g,Z)
        if loads.max(): scale=min(scale,capacities[i]*den/int(loads.max()))
    cert=scale*F(int(f@Z),n*n*sub**3*den)
    print("n,axes,metric,positive voxels,certified continuous lower ratio:",
          n,len(axes),label,np.count_nonzero(Z),cert,float(cert),flush=True)

# Also test one common, near-flat metric, normalizing exactly against polar rays.
rays={prim(np.cross(a,b)) for a,b in combinations(N,2) if np.cross(a,b).any()}
g=(100,100,1)
def sq(v): return sum(t*x*x for t,x in zip(g,v))
def b(v): return F(int(np.abs(N2@v).sum()),4*24**2)
M=max(F(sq(v))/b(v)**2 for v in rays) # G=diag(g)/M.
# Round sqrt(M/sq(d)) DOWN so every reported certificate remains valid.
from math import isqrt
def sqrt_lower(a):
    return F(isqrt((a.numerator*10**16)//a.denominator),10**8)
fixed=[sqrt_lower(M/sq(tuple(map(int,d)))) for d in D]
ind=[1/z for z in br]
print("shared G = diag(100,100,1) /",M,flush=True)
for n in (8,12,16):
    data=setup(n)
    if n==12: pack(n,12,data,four,ind,"independent")
    pack(n,12,data,range(13),ind,"independent")
    pack(n,12,data,range(13),fixed,"shared")
```
