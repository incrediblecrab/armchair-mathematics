```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog

# Does the full-Frobenius exclusion at the two-pair example survive
# INDEPENDENT perturbations of all five Alice directions, for EVERY W?
L = 65
U = np.array([(65,0),(0,65),(52,39),(60,-25),(33,-56)], dtype=int)
assert all((U*U).sum(axis=1) == L*L)
pairs = list(it.combinations(range(5), 2))
assert all(5*U[i,0]*U[j,0]+16*U[i,1]*U[j,1] == 0 for i,j in [(0,1),(2,3)])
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
P = [[rays.index(tuple(int(i==a)+sg*int(i==b) for i in range(5)))
      for sg in (1,-1)] for a,b in pairs]
wi = [()] + pairs + list(it.combinations(range(5),4))
W = np.array([np.prod(S[:,ix],axis=1,dtype=int) for ix in wi])
assert A.shape==(140,16) and np.array_equal(W@W.T,16*np.eye(16,dtype=int))

# Write C=WW^T=((1+x,y),(y,1-x))/2. The PSD domain is the closed unit disk.
def coeff(u,v):
    a,b=u
    c,d=v
    return (a*c+b*d,a*c-b*d,a*d+b*c)

Z = R@U
rayc = np.array([coeff(z,z) for z in Z])
pairc = np.array([coeff(U[i],U[j]) for i,j in pairs])
Ktan = 1<<18
scale = 1<<30
start = time.monotonic()
stats = Counter()
opts = dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10)

@lru_cache(None)
def model(ex):
    I=[0]+[1+j for j in ex]
    J=[i for i in range(16) if i not in I]
    E,Q=W[I],W[J]
    keep=np.ones(140,bool)
    for k in ex:
        keep[P[k]]=False
    G=np.vstack([A[keep], np.eye(16,dtype=int)])
    # For |u'_i-u_i|<=rho, each locked g_ij=u_i^T C u_j changes by <=2rho.
    # Correct p_s by sum(delta_g_ij*s_i*s_j)/16; Walsh orthogonality
    # restores the moments and preserves mass. Each retained ray norm rises
    # by <=rho*||h||_1. Include the nonnegativity cost in the same bound.
    B16=16*np.r_[abs(R[keep]).sum(axis=1),np.zeros(16,dtype=int)]
    B16+=2*abs(G@E[1:].T).sum(axis=1)
    return E,Q,keep,G,B16,np.c_[-G,B16/16]

@lru_cache(maxsize=6000)
def cell(n,i,j):
    corners=np.array([(n,i+a,j+b) for a,b in it.product((0,1),repeat=2)])
    D=2*L*L*n
    f=corners@rayc.T
    g=corners@pairc.T
    gap=2*n*pairc[:,0]-g
    dist=abs(gap.sum(axis=0)/4)/np.maximum(gap.ptp(axis=0)/2 if hasattr(gap,"ptp") and np.lib.NumpyVersion(np.__version__)<"2.0.0" else np.ptp(gap,axis=0)/2,1)
    choices=[]
    for cutoff in (1.7,1.,3.,5.,8.):
        ex=tuple(np.flatnonzero(dist<=cutoff+1e-12))
        if len(ex)<=6 and ex not in choices:
            choices.append(ex)
    d=np.sqrt(np.maximum(f.mean(axis=0)/D,rayc[:,0]/(128*L*L)))
    dn=np.maximum(1,np.rint(d*Ktan).astype(np.int64))
    return D,f,g,dn,choices

@lru_cache(maxsize=20000)
def radius(n,i,j,ex):
    D,f,g,dn,_=cell(n,i,j)
    E,Q,keep,G,B16,B=model(ex)
    z=dn[keep].astype(object)
    # For a true PSD C the norm is sqrt(f/D), bounded by the affine tangent
    # (f/D+d^2)/(2d). Affine bounds and locked moments interpolate from the
    # four corners even when an individual corner lies outside the PSD disk.
    dens=np.r_[2*z*Ktan*D,np.ones(16,dtype=object)]
    valid=B16>0
    best=scale
    for k in range(4):
        nums=np.r_[f[k,keep].astype(object)*Ktan**2+D*z*z,np.zeros(16,dtype=object)]
        mom=np.array([D,*g[k,list(ex)]],dtype=object)
        rhs=np.array(nums/dens,float)
        fit=linprog(np.r_[np.zeros(16),-1.],A_ub=B,b_ub=-rhs,
                    A_eq=np.c_[E,np.zeros(len(E))],b_eq=np.array(mom/D,float),
                    bounds=[(None,None)]*17,method="highs-ds",options=opts)
        stats["LPs"]+=1
        if not fit.success or fit.x[-1]<=0:
            return 0
        m=1<<46
        qr=np.array([round(float(v)*m) for v in Q@fit.x[:16]],dtype=object)
        N=m*(E.T@mom)+D*(Q.T@qr)
        K=16*D*m
        assert np.array_equal(E@N,16*m*mom) and sum(N)==K
        slack=dens*(G@N)-K*nums
        if min(slack)<0:
            return 0
        certified=int(min((16*scale*slack[valid])//(K*dens[valid]*B16[valid])))
        assert min(16*scale*slack-certified*K*dens*B16)>=0
        best=min(best,certified)
    stats["exact four-corner lifts"]+=1
    return best

def intersects(n,i,j):
    return max(0,i,-i-1)**2+max(0,j,-j-1)**2<=n*n

previous={}
def cover(goal):
    todo=[(4,i,j) for i in range(-4,4) for j in range(-4,4)]
    proved=[]
    while todo:
        n,i,j=key=todo.pop()
        if not intersects(n,i,j):
            continue
        if time.monotonic()-start>242:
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
            proved.append((key,val,ex))
        elif n<256:
            todo.extend((2*n,2*i+a,2*j+b) for a,b in it.product((0,1),repeat=2))
        else:
            return None,("unresolved square",key,"certified radius there",str(F(val,scale)))
    return proved,None

last=None
for denominator in (65536,8192,2048,1024,512,256,128,64,32):
    proved,why=cover(scale//denominator)
    if proved is None:
        print("radius",str(F(1,denominator)),"not covered by this run:",why,flush=True)
        break
    r=F(min(v for _,v,_ in proved),scale)
    last=(r,proved)
    print("EXACT uniform radius",str(r),">=",str(F(1,denominator)),
          "certified disk cells by denominator",dict(Counter(n for (n,i,j),_,_ in proved)),
          "cumulative computations",dict(stats),flush=True)

if last:
    r,proved=last
    print("RESULT: for every five planar unit rows individually within distance",r,
          "of the respective rows",U.tolist(),"/65, Eq. (20) holds for ALL M and Bob.")
    print("Reason for the exempted pair rays: (1 +/- u_i^T C u_j)^2",
          "- (u_i +/- u_j)^T C (u_i +/- u_j) = (u_i^T(I-C)u_j)^2;",
          "the corrected distribution uses the actual perturbed pair moments.")
    print("All 140 rays covered on the whole disk; number of certificate cells",
          len(proved),"locked moments per cell",dict(Counter(len(e) for _,_,e in proved)))
    # Exact sharpness in the paper's definitions for every U in this result:
    # use a CHSH block and orthogonal Bob vectors, padding M with zero columns.
    M=np.zeros((5,5),dtype=int)
    M[:2,:2]=[[1,1],[1,-1]]
    V=np.array([(1,0),(0,1),(1,0),(1,0),(1,0)])
    H=U.T@M@V
    beta=max(abs(S@M).sum(axis=1))
    print("At center, padded CHSH H",H.tolist(),"/65; Frobenius squared",
          F(int((H*H).sum()),65**2),"beta_C",beta)
```
