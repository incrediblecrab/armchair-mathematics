```python
import itertools as it
import math
import time
from collections import Counter
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog

# At C=diag(16,5)/21 these rows have two tight pairs: (0,1) and (2,3).
# Keep the five Alice directions fixed and test the ENTIRE disk C=W W^T,
# tr(C)=1. Success excludes this U for Eq. (20) itself, not just for
# projections along one W. Bob's directions and the number of columns are free.
L = 65
U = np.array([(65,0),(0,65),(52,39),(60,-25),(33,-56)], dtype=int)
assert all((U*U).sum(axis=1)==L*L)
assert all(5*U[i,0]*U[j,0]+16*U[i,1]*U[j,1]==0 for i,j in [(0,1),(2,3)])
S = np.array([(1,)+s for s in it.product((-1,1), repeat=4)], dtype=int)
rays = set()
for shape in [(0,0,0,1,1),(0,1,1,1,1),(1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for sg in it.product((-1,1), repeat=5):
            h = tuple(i*j for i,j in zip(pat,sg))
            if next(v for v in h if v)>0:
                rays.add(h)
rays = sorted(rays)
R = np.array(rays)
A = abs(R@S.T)
pairs = list(it.combinations(range(5),2))
P = np.array([[rays.index(tuple(int(i==a)+sg*int(i==b) for i in range(5)))
               for sg in (1,-1)] for a,b in pairs])
wi = [()] + pairs + list(it.combinations(range(5),4))
W = np.array([np.prod(S[:,ix],axis=1,dtype=int) for ix in wi])
assert A.shape==(140,16) and np.array_equal(W@W.T,16*np.eye(16,dtype=int))

# C=((1+x,y),(y,1-x))/2. Each true squared ray norm is an affine function.
# Form coefficients of that function and of g_ij=u_i^T C u_j.
def coeff(u,v):
    a,b=u
    c,d=v
    return (a*c+b*d,a*c-b*d,a*d+b*c)

Z = R@U
rayc = np.array([coeff(z,z) for z in Z])
pairc = np.array([coeff(U[i],U[j]) for i,j in pairs])
assert min(rayc[:,0])>0
Ktan = 1<<18
start = time.monotonic()
stats = Counter()
hist = Counter()
opts = dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10)

@lru_cache(None)
def model(ex):
    I=[0]+[1+j for j in ex]
    J=[i for i in range(16) if i not in I]
    keep=np.ones(140,bool)
    if ex:
        keep[P[list(ex)].ravel()]=False
    G=np.vstack([A[keep], np.eye(16,dtype=int)])
    return W[I],W[J],G,np.c_[-G,np.ones(len(G))],keep

def prove_cell(n,i,j):
    # The cell is [i/n,(i+1)/n] x [j/n,(j+1)/n], including its boundary.
    corners=np.array([(n,i+a,j+b) for a,b in it.product((0,1),repeat=2)])
    D=2*L*L*n
    f=corners@rayc.T
    g=corners@pairc.T
    # Contact iff u_i^T(I-C)u_j = 0. Treat nearby pair contacts explicitly.
    gap=2*n*pairc[:,0]-g
    mid=np.abs(gap.sum(axis=0)/4)
    half=(gap.max(axis=0)-gap.min(axis=0))/2
    distance=mid/np.maximum(half,1)
    needed=np.flatnonzero(distance<=1+1e-12)
    if len(needed)>4:
        return False
    # One affine upper bound for sqrt(f/D) on the ENTIRE cell:
    # sqrt(v) <= (v+d^2)/(2d) for v>=0. Only its four vertex
    # inequalities need certificates. Corners need not themselves be PSD.
    d=np.sqrt(np.maximum(f.mean(axis=0)/D,rayc[:,0]/(128*L*L)))
    dn=np.maximum(1,np.rint(d*Ktan).astype(np.int64))
    d=dn/Ktan
    target=(f/D+d*d)/(2*d)

    choices=[]
    for cutoff in (1.7,1.,3.,5.):
        ex=tuple(np.flatnonzero(distance<=cutoff+1e-12))
        if len(ex)<=5 and ex not in choices:
            choices.append(ex)
    for ex in choices:
        E,Q,G,B,keep=model(ex)
        exact_ok=True
        for k in range(4):
            mom=np.array([D,*g[k,list(ex)]],dtype=int)
            rhs=np.r_[target[k,keep],np.zeros(16)]
            fit=linprog(np.r_[np.zeros(16),-1.],A_ub=B,b_ub=-rhs,
                        A_eq=np.c_[E,np.zeros(len(E))],b_eq=mom/D,
                        bounds=[(None,None)]*17,method="highs-ds",options=opts)
            stats["LPs"]+=1
            if not fit.success or fit.x[-1]<-1e-9:
                exact_ok=False
                break
            free=Q@fit.x[:16]
            dz=dn[keep].astype(object)
            fz=f[k,keep].astype(object)
            for bits in (30,44,52):
                m=1<<bits
                qr=np.array([round(float(v)*m) for v in free],dtype=object)
                N=m*(E.T@mom.astype(object))+D*(Q.T@qr)
                K=16*D*m
                assert sum(N)==K and np.array_equal(E@N,16*m*mom.astype(object))
                if min(N)<0:
                    continue
                left=2*dz*Ktan*D*(A[keep]@N)
                right=K*(fz*Ktan**2+D*dz**2)
                if min(left-right)>=0:
                    break
            else:
                stats["uncertified lifts"]+=1
                exact_ok=False
                break
        if exact_ok:
            # Bilinear interpolation of the four distributions preserves the
            # affine g_ij and the retained affine bounds. At any actual PSD C,
            # (1 +/- g_ij)^2 - ||W^T(u_i +/- u_j)||^2
            # = (u_i^T(I-C)u_j)^2 >= 0, and |g_ij|<=1.
            hist[len(ex)]+=1
            return True
    return False

def disk_intersects(n,i,j):
    a=max(i,0,-i-1)
    b=max(j,0,-j-1)
    return a*a+b*b<=n*n

cells=[(i,j) for i in range(-4,4) for j in range(-4,4)]
n=4
while cells and n<=4096:
    bad=[]
    for k,(i,j) in enumerate(cells):
        if time.monotonic()-start>242:
            bad.extend(cells[k:])
            break
        if not disk_intersects(n,i,j):
            stats["outside cells"]+=1
        elif prove_cell(n,i,j):
            stats["certified cells"]+=1
        else:
            bad.append((i,j))
    print("grid denominator",n,"unresolved cells",len(bad),
          "cumulative counts",dict(stats),flush=True)
    if not bad:
        cells=[]
        break
    if time.monotonic()-start>242 or n==4096:
        print("first unresolved closed squares (n,i,j)",[(n,i,j) for i,j in bad[:12]],flush=True)
        # Disk centered at 0 covered up to the nearest unresolved square.
        r2=min(max(i,0,-i-1)**2+max(j,0,-j-1)**2 for i,j in bad)
        print("certified open central disk x^2+y^2 <",r2,"/",n*n,flush=True)
        break
    cells=[(2*i+a,2*j+b) for i,j in bad for a,b in it.product((0,1),repeat=2)]
    n*=2
if not cells:
    print("EXACT: for U with rows",U.tolist(),"/",L,
          "Eq. (20) holds for every real 5 x m M and all unit Bob vectors in any dimension.")
    print("Sharpness for these five rows: at C=diag(16,5)/21,",
          "weights 1/2 on e0+e1 and e0-e1 attain 1.")
print("certified cells by number of prescribed pair moments",dict(hist),flush=True)
```
