```python
import itertools as it
import time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog

# Retry the full-disk neighborhood certificate. NumPy scalars in an object
# array can still overflow: convert every exact-verifier input to Python int.
def big(a):
    v = np.asarray(a)
    return np.array([int(x) for x in v.flat], dtype=object).reshape(v.shape)

L = 65
U = np.array([(65,0),(0,65),(52,39),(60,-25),(33,-56)], dtype=int)
assert all((U*U).sum(axis=1) == L*L)
pairs = list(it.combinations(range(5), 2))
assert all(5*U[i,0]*U[j,0]+16*U[i,1]*U[j,1] == 0 for i,j in [(0,1),(2,3)])
S = np.array([(1,)+s for s in it.product((-1,1), repeat=4)])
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
P = [[rays.index(tuple(int(i==a)+sg*int(i==b) for i in range(5)))
      for sg in (1,-1)] for a,b in pairs]
wi = [()] + pairs + list(it.combinations(range(5),4))
W = np.array([np.prod(S[:,ix],axis=1,dtype=int) for ix in wi])
assert A.shape==(140,16) and np.array_equal(W@W.T,16*np.eye(16,dtype=int))

# C=((1+x,y),(y,1-x))/2. A trace-one C is PSD iff x*x+y*y<=1.
def coeff(u,v):
    a,b=map(int,u)
    c,d=map(int,v)
    return (a*c+b*d,a*c-b*d,a*d+b*c)

Z = R@U
rayc = np.array([coeff(z,z) for z in Z])
pairc = np.array([coeff(U[i],U[j]) for i,j in pairs])
Ktan = 1<<18
scale = 1<<30
start = time.monotonic()
stats = Counter()

@lru_cache(None)
def model(ex):
    I=[0]+[1+j for j in ex]
    J=[i for i in range(16) if i not in I]
    E,Q=W[I],W[J]
    keep=np.ones(140,bool)
    for k in ex:
        keep[P[k]]=False
    G=np.vstack([A[keep], np.eye(16,dtype=int)])
    # Correct each prescribed moment by delta_ij after changing unit rows.
    # |delta_ij|<=2*rho. Adding sum(delta_ij*s_i*s_j)/16 to each probability
    # restores these moments, by Walsh orthogonality. Changes in retained ray
    # norms cost at most rho*||h||_1. Also protect probability nonnegativity.
    B16=16*np.r_[abs(R[keep]).sum(axis=1),np.zeros(16,dtype=int)]
    B16+=2*abs(G@E[1:].T).sum(axis=1)
    return E,Q,keep,big(G),big(B16),np.c_[-G,B16/16],big(E),big(Q)

@lru_cache(maxsize=6000)
def cell(n,i,j):
    corners=np.array([(n,i+a,j+b) for a,b in it.product((0,1),repeat=2)])
    D=2*L*L*n
    f=corners@rayc.T
    g=corners@pairc.T
    gap=2*n*pairc[:,0]-g
    dist=abs(gap.sum(axis=0)/4)/np.maximum(np.ptp(gap,axis=0)/2,1)
    choices=[]
    for cutoff in (1.7,1.,3.,5.,8.):
        ex=tuple(map(int,np.flatnonzero(dist<=cutoff+1e-12)))
        if len(ex)<=6 and ex not in choices:
            choices.append(ex)
    d=np.sqrt(np.maximum(f.mean(axis=0)/D,rayc[:,0]/(128*L*L)))
    dn=np.maximum(1,np.rint(d*Ktan).astype(np.int64))
    return D,f,g,dn,choices

@lru_cache(maxsize=25000)
def radius(n,i,j,ex):
    D,f,g,dn,_=cell(n,i,j)
    E,Q,keep,G,B16,B,Ez,Qz=model(ex)
    z=big(dn[keep])
    dens=np.r_[2*z*Ktan*D,big([1]*16)]
    valid=B16>0
    best=scale
    for k in range(4):
        # A rational affine majorant (v+d*d)/(2*d) dominates sqrt(v).
        # Only the interpolated points inside the disk need v>=0.
        nums=np.r_[big(f[k,keep])*Ktan**2+D*z*z,big([0]*16)]
        mom=big([D,*map(int,g[k,list(ex)])])
        rhs=np.array(nums/dens,float)
        fit=linprog(np.r_[np.zeros(16),-1.],A_ub=B,b_ub=-rhs,
                    A_eq=np.c_[E,np.zeros(len(E))],b_eq=np.array(mom/D,float),
                    bounds=[(None,None)]*17,method="highs-ds",
                    options=dict(primal_feasibility_tolerance=1e-10,
                                 dual_feasibility_tolerance=1e-10))
        stats["guiding LPs"]+=1
        if not fit.success or fit.x[-1]<=0:
            return 0
        m=1<<46
        qr=big([round(float(v)*m) for v in Q@fit.x[:16]])
        N=m*(Ez.T@mom)+D*(Qz.T@qr)
        K=16*D*m
        assert all(type(v) is int for v in N)
        assert np.array_equal(Ez@N,16*m*mom) and sum(N)==K
        slack=dens*(G@N)-K*nums
        if min(slack)<0:
            return 0
        certified=min((16*scale*slack[valid])//(K*dens[valid]*B16[valid]))
        assert type(certified) is int and min(16*scale*slack-certified*K*dens*B16)>=0
        best=min(best,certified)
    stats["verified four-corner systems"]+=1
    return best

def intersects(n,i,j):
    return max(0,i,-i-1)**2+max(0,j,-j-1)**2<=n*n

def children(n,i,j):
    return [(2*n,2*i+a,2*j+b) for a,b in it.product((0,1),repeat=2)]

roots=[(4,i,j) for i in range(-4,4) for j in range(-4,4)]
previous={}
def cover(goal):
    todo=roots.copy()
    leaves={}
    while todo:
        key=todo.pop()
        if not intersects(*key):
            continue
        if time.monotonic()-start>235:
            return None,"time budget"
        val,ex=previous.get(key,(0,()))
        if val<goal:
            for cand in cell(*key)[4]:
                v=radius(*key,cand)
                if v>val:
                    val,ex=v,cand
                if val>=goal:
                    break
            previous[key]=(val,ex)
        if val>=goal:
            leaves[key]=(val,ex)
        elif key[0]<256:
            todo.extend(children(*key))
        else:
            return None,("unresolved square",key,"verified reserve",str(F(val,scale)))
    # Check closed-disk coverage directly from leaf keys, independently of
    # the decision to split a square during the search.
    maxn=max(n for n,_,_ in leaves)
    def covered(key):
        if key in leaves or not intersects(*key):
            return True
        return key[0]<maxn and all(covered(c) for c in children(*key))
    assert all(covered(key) for key in roots)
    return leaves,None

last=None
for denominator in (65536,8192,2048,1024,512,256,128,64,32):
    leaves,why=cover(scale//denominator)
    if leaves is None:
        print("radius",str(F(1,denominator)),"not covered:",why,flush=True)
        break
    r=F(min(v for v,_ in leaves.values()),scale)
    last=(r,leaves)
    print("EXACT full-disk radius",str(r),">=",str(F(1,denominator)),
          "certified cells",len(leaves),"by denominator",dict(Counter(n for n,_,_ in leaves)),
          "cumulative computations",dict(stats),flush=True)

if last:
    r,leaves=last
    print("RESULT: for every five planar unit directions independently within distance",r,
          "of the respective rows",U.tolist(),"/65, Eq. (20) holds for every 5 x m M",
          "and all unit Bob vectors of arbitrary dimension.",flush=True)
    print("At each true C interpolate the corner probabilities; then correct the locked",
          "moments to g_ij = u_i^T C u_j for the perturbed unit rows.",
          "Their pair rays hold because (1 +/- g_ij)^2 - (u_i +/- u_j)^T C (u_i +/- u_j)",
          "= (u_i^T(I-C)u_j)^2, and |g_ij|<=1.",flush=True)
    # All 11112 and 01111 rays are retained on EVERY cell. Using only half
    # the row radius therefore leaves an exact strictly positive score deficit
    # for any normalized ray weights carrying mass on these two types.
    print("At radius",r/2,"normalized score <= 1 -",r/2,
          "* sum_{non-pair h} lambda_h ||h||_1; hence for 11112 mass >= 1/8,",
          "score <=",1-3*r/8,"strictly below 1.",flush=True)
    M=np.zeros((5,5),dtype=int)
    M[:2,:2]=[[1,1],[1,-1]]
    V=np.array([(1,0),(0,1),(1,0),(1,0),(1,0)])
    H=U.T@M@V
    beta=int(max(abs(S@M).sum(axis=1)))
    print("Unrestricted sharpness at center: padded CHSH H",H.tolist(),"/65;",
          "Frobenius squared",F(int((H*H).sum()),65**2),"beta_C",beta)
```
