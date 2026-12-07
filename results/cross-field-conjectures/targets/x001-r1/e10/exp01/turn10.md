```python
import os
for env in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"
import itertools, math, time
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Recover an algebraic optimum, rather than two close rational bounds,
# for the non-elementary radial cut found in turn 4.
H = 1 << 112
def box(rad,z):
    t=math.isqrt(H*H*rad//z)
    return F(t,H),F(t+int(t*t*z != H*H*rad),H)

def target(A,B,fs):
    g=A*A+B*B
    vs=[v for i,j in fs for v in ((i,j),(-j,i))]
    cb=[]
    for i,j in fs:
        for sg in (1,-1):
            for v,w in vs:
                z=A*A*v*v+B*B*w*w
                lo=hi=F(0)
                for u,s,e in ((i,j,1),(-j,i,sg)):
                    cf=F(e*(A*A*u*v+B*B*s*w),(i*i+j*j)*g)
                    l,h=box(A*A*u*u+B*B*s*s,z)
                    lo+=min(cf*l,cf*h); hi+=max(cf*l,cf*h)
                cb.append((lo,hi))
    return cb

def face(k):
    n=2*k
    S=1-2*((np.arange(1<<(n-1))[:,None]>>np.arange(n))&1)
    free=1-2*((np.arange(1<<k)[:,None]>>np.arange(k))&1)
    eq=(S[:,::2]==S[:,1::2])[:,None,:]
    T=np.empty((len(S),len(free),n),np.int8)
    T[:,:,::2]=np.where(eq,S[:,None,::2],free)
    T[:,:,1::2]=np.where(eq,free,S[:,None,::2])
    Z=(S[:,None,:,None]*T[:,:,None,:]).reshape(-1,n*n).astype(np.int8)
    Q=np.kron(np.eye(k,dtype=int),[[1,1],[1,-1]]).ravel()
    keep=np.ones(n*n,bool)
    keep[(np.arange(k)*2+1)*(n+1)]=False
    return Z,Q,keep

def linbox(a,cb):
    l=h=F(0)
    for t,(x,y) in zip(a,cb):
        if t:
            l+=t*(x if t>0 else y)
            h+=t*(y if t>0 else x)
    return l,h

def invcheck(B,cb):
    inv=sp.Matrix(B.tolist()).inv()
    return [linbox([F(int(x.p),int(x.q)) for x in inv.row(j)],cb)
            for j in range(B.shape[1])]

def small():
    fs=[(143,24),(55,48),(5,12)]
    D=np.array([[0,0,0,2,0,-2],[0,0,0,0,-2,-2],[2,0,-1,-1,0,2],
                [2,-2,-1,0,2,-1],[0,0,1,1,-1,-1],[0,2,1,-2,-1,0]],int).ravel()
    Z,Q,keep=face(3)
    cb=target(8,7,fs)
    score=Z@D
    gamma=int(score.max())
    cent=F(int(Q@D),2)
    sig=linbox(D.tolist(),cb)
    rad=((gamma-cent)/(sig[1]-cent),(gamma-cent)/(sig[0]-cent))
    # In addition to the three diagonal CHSH equations, eliminate one
    # coordinate using D. All four omitted coordinates are then determined.
    j=15  # choose after eliminating the CHSH pivots
    piv=(2*np.arange(3)+1)*7
    red=D.copy()
    for b,p in enumerate(piv):
        ix=2*b*7+np.array([0,1,6,7])
        red[ix]+=red[p]*np.array([1,1,1,-1])
    j=int(np.flatnonzero((red!=0)&keep)[0])
    keep[j]=False
    ac=[(F(1),F(1))]
    for (l,h),q in zip(cb,Q):
        z=F(int(q),2)
        vals=[z+r*(v-z) for r in rad for v in (l,h)]
        ac.append((min(vals),max(vals)))
    ac=[ac[0]]+[ac[i+1] for i in np.flatnonzero(keep)]
    tight=np.flatnonzero(score==gamma)
    BB=np.vstack([np.ones(len(tight),int),Z[tight][:,keep].T])
    y=np.array([float((l+h)/2) for l,h in ac])
    ok=False
    for seed in range(10):
        r=linprog(np.random.default_rng(seed).random(len(tight)),A_eq=BB,b_eq=y,
                  bounds=(0,None),method="highs-ds")
        if not r.success:
            continue
        nz=np.flatnonzero(r.x>1e-10)
        if len(nz)!=len(y):
            continue
        w=invcheck(BB[:,nz],ac)
        if min(l for l,h in w)>0:
            ok=True
            break
    assert ok
    print("EXACT OPTIMUM rho = (gamma-center)/(<D,C>-center); gamma",gamma,
          "center",cent,"enclosure x 1e15",math.floor(rad[0]*10**15),
          math.ceil(rad[1]*10**15),"tight of total",len(tight),len(Z),
          "additional eliminated flattened coordinate",j,flush=True)
    print("PRIMAL SIMPLEX (zero-based assignment ids)",tight[nz].tolist(),
          "minimum weight >=",math.floor(min(l for l,h in w)*10**12),"/1e12",flush=True)
    vals=[]
    for i in range(36):
        for a in (-1,1):
            vals.append(([i],[a],1))
    for (i,j),(a,b) in itertools.product(itertools.combinations(range(6),2),repeat=2):
        for s in itertools.product((-1,1),repeat=4):
            if math.prod(s)==-1:
                vals.append(([6*i+a,6*i+b,6*j+a,6*j+b],list(s),2))
    ell=[]
    for ix,v,b in vals:
        z=F(sum(int(Q[i])*t for i,t in zip(ix,v)),2)
        if b==z:
            continue
        x,y=linbox(v,[cb[i] for i in ix])
        if y>z:
            ell.append(((b-z)/(y-z),(b-z)/(x-z) if x>z else F(10**20),ix,v,b))
    best=min(a[1] for a in ell)
    active=[a for a in ell if a[0]<=best]
    print("EARLIEST ELEMENTARY",[(a[2],a[3],a[4]) for a in active],
          "radius enclosure x 1e15",math.floor(min(a[0] for a in ell)*10**15),
          math.ceil(best*10**15),flush=True)

small()

# Revisit the lone unverified four-frame sample. First reproduce the
# coarse certificate; then invert its simplex over Q and enclose the
# weights for the algebraic point C itself.
dirs={(1,0)}
for v in range(2,15):
    for u in range(1,v):
        if math.gcd(u,v)==1:
            i,j=v*v-u*u,2*u*v
            g=math.gcd(i,j)
            dirs.add((i//g,j//g))
dirs=sorted(dirs,key=lambda d:F(d[1],d[0]))
rng=np.random.default_rng(411027)
spec=[(4,3),(8,7),(2,1),(3,1),(5,1),(8,1),(16,1),(32,1),(17,12),(7,3)]
for k in (3,4):
    if k==4:
        Z,Q,keep=face(k)
        X=(2*Z[:,keep]-Q[keep]).T.astype(float)/2
        h0=1<<46
        fixed=0
        direct=0
    for rep in range(180 if k==3 else 84):
        if rep%4==0:
            first=int(rng.integers(len(dirs)-2*k))
            ix=first+rng.choice(2*k,k,replace=False)
        elif rep%4==1:
            ix=rng.choice(len(dirs),k-1,replace=False)
            ix=np.r_[0,1+np.asarray(ix)%(len(dirs)-1)]
            if len(set(ix))!=k:
                continue
        else:
            ix=rng.choice(len(dirs),k,replace=False)
        if k==3:
            continue
        A,B=spec[rep%10]
        fs=[dirs[int(i)] for i in sorted(ix)]
        cb=target(A,B,fs)
        cc=np.array([float((l+h)/2) for l,h in cb])
        dst=(cc-Q/2)[keep]
        r=linprog(np.ones(len(Z)),A_eq=X,b_eq=dst,bounds=(0,None),
                  method="highs-ds",options={"primal_feasibility_tolerance":1e-10,
                                            "dual_feasibility_tolerance":1e-10})
        if not r.success:
            print("incomplete",rep,r.message,flush=True)
            continue
        nz=np.flatnonzero(r.x>0)
        m=np.floor(h0*r.x[nz]).astype(np.int64)
        zz=m@(2*Z[nz].astype(np.int64)-Q)
        err=max(abs(2*h0*v-h0*int(q)-int(z)) for bb,q,z in zip(cb,Q,zz) for v in bb)
        slack=h0-int(m.sum())-len(Q)*err
        if slack>0:
            direct+=1
            continue
        mat=2*Z[nz][:,keep].T.astype(np.int64)-Q[keep,None]
        bc=[(2*cb[i][0]-int(Q[i]),2*cb[i][1]-int(Q[i])) for i in np.flatnonzero(keep)]
        if len(nz)==len(bc):
            w=invcheck(mat,bc)
            reserve=1-sum(h for l,h in w)
            if min(l for l,h in w)>=0 and reserve>=0:
                fixed+=1
                print("REFINED EXACT LOCAL",rep,A,B,fs,"unused barycenter mass >=",
                      math.floor(reserve*2**60),"/2^60",flush=True)
                continue
        print("NEEDS REFINEMENT",rep,A,B,fs,"support",len(nz),
              "approx cost",r.fun,flush=True)
print("four-frame exact local",direct+fixed,"of 84",flush=True)
```
