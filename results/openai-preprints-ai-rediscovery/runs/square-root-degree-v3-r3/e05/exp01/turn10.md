```python
from math import comb
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from scipy.spatial import ConvexHull

# Retain a single actual gate per integer program, not a homogenized
# mixture. The integer variables are aggregate bit-monomial coefficients:
# F(x,y)=sum c_ab*x^a*y^b for the positive/negative derivative banks.
# Four edges and both diagonals are scalar Boolean quartic responses.
# Enforce their entire scalar coefficient hulls, plus the same hulls on
# intermediate lines (mixtures of randomly restricted Boolean gates).
def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0

def minenergy(t,m):
    if not m:return 0 if not t else 10000
    a,b=divmod(abs(t),m)
    return m*a*a+b*(2*a+1)

def wal(q):
    return tuple((8 if j==0 else 0)-sum(q[h]*(-1)**j*ch(h,j)*2**(4-h)
                 for h in range(j,5)) for j in range(5))

@lru_cache(None)
def scalar(n):
    S=[]
    for a,z,E,J in product(range(2),range(2),range(n+1),range(n+1)):
        b=(1-2*a)*E
        A=z-a-b
        H=(2*z-1)*J-b-2*A
        for t in range(17):
            e=t-16*a-8*b-4*A+2*H
            q=(a,b,A-H+e,H-2*e,e)
            w=wal(q)
            en=[minenergy(v,ch(n,j)) for j,v in enumerate(w)]
            if sum(en)>64:continue
            if 8*abs(w[1])>4*(64-en[0])-3*en[1]-2*en[2]-en[3]:continue
            if any(not 0<=sum(c*ch(n-j,k-j) for j,c in enumerate(q) if j<=n)<=ch(n,k)
                   for k in range(n+1)):continue
            S.append(q)
    return np.array(sorted(set(S)),dtype=int)

@lru_cache(None)
def facets(n):
    d=min(n,4)
    S=scalar(n)[:,:d+1]
    if n==0:return np.array([[1],[-1]]),np.array([1.,0.])
    # Round only for point deduplication: using fewer facets is a relaxation.
    eq=ConvexHull(S).equations
    _,ii=np.unique(np.round(eq,8),axis=0,return_index=True)
    V=eq[ii,:-1]
    return V,(V@S.T).max(axis=1)+1.e-9

def affine_powers(a,b,j):
    return np.array([ch(j,i)*a**(j-i)*b**i for i in range(j+1)])

def setup(m,k):
    n=m+k
    ab=[(a,b) for a in range(min(m,4)+1) for b in range(min(k,4-a)+1)]
    l=len(ab)
    mult=np.array([ch(m,a)*ch(k,b) for a,b in ab])
    W=np.array([[-(-1)**(a+b)*ch(h,a)*ch(j,b)*2**(4-h-j) for h,j in ab]
                for a,b in ab])
    w0=np.array([8 if a+b==0 else 0 for a,b in ab])
    mats=[]; rhs=[]
    def add(c,e,h):
        mats.append(np.r_[c,e]);rhs.append(h)
    zero=np.zeros(l)
    for i,j in product(range(m+1),range(k+1)):
        v=np.array([ch(m-a,i-a)*ch(k-b,j-b) for a,b in ab])
        add(v,zero,ch(m,i)*ch(k,j));add(-v,zero,0)
    for i in range(l):
        u=zero.copy();u[i]=-1
        for j in range(1+min(7,int(8/mult[i]**0.5))):
            for s in (-1,1):
                add(s*(2*j+1)*W[i],u,j*(j+1)*mult[i]-s*(2*j+1)*w0[i])
    add(zero,np.ones(l),64)
    for idx,bank in [(0,m),(1,k)]:
        if bank:
            i=ab.index((1,0) if idx==0 else (0,1))
            for s in (-1,1):
                add(8*s*W[i],-np.array([r[idx] for r in ab]),-8*s*w0[i])
    lines=[(0,1,0,1,n),(0,1,1,-1,n)]
    for h in (0.,0.25,0.5,0.75,1.):
        lines.extend([(0,1,h,0,m),(h,0,0,1,k)])
    for a,b,c,d,free in lines:
        V,H=facets(free)
        M=np.zeros((5,l))
        for i,(u,v) in enumerate(ab):
            col=np.convolve(affine_powers(a,b,u),affine_powers(c,d,v))
            M[:len(col),i]=col
        P=V@M[:V.shape[1]]
        for x,t in zip(P,H):add(x,zero,t)
    A=np.array(mats)
    # Normalize rows to improve conditioning; remove redundant copies.
    h=np.array(rhs)
    keep=np.max(abs(A),axis=1)>1.e-12
    A=A[keep];h=h[keep]
    scale=np.max(abs(A),axis=1)
    A=A/scale[:,None];h=h/scale
    _,ii=np.unique(np.round(np.c_[A,h],9),axis=0,return_index=True)
    cons=LinearConstraint(csr_matrix(A[ii]),-np.inf,h[ii]+1.e-8)
    return ab,cons

def support(n,p,slope,limit):
    vals=[]
    for m in range(n+1):
        ab,con=setup(m,n-m)
        l=len(ab)
        q=np.array([p**(a+b) for a,b in ab])
        y=np.array([(a-b)*p**max(0,a+b-1) for a,b in ab])
        objective=np.r_[y-slope*q,np.zeros(l)]
        sol=milp(-objective,integrality=np.r_[np.ones(l),np.zeros(l)],
                 bounds=Bounds(np.r_[np.full(l,-10000),np.zeros(l)],
                               np.r_[np.full(l,10000),np.full(l,64)]),
                 constraints=con,options={'time_limit':limit,'mip_rel_gap':0.00005})
        ub=slope*p-sol.mip_dual_bound if sol.mip_dual_bound is not None else float('inf')
        if sol.x is not None:
            v=np.rint(sol.x[:l]).astype(int)
            vals.append((slope*p+float((y-slope*q)@v),ub,m,float(q@v),float(y@v),
                        tuple((a,b,int(c)) for (a,b),c in zip(ab,v) if c)))
        else:vals.append((-float('inf'),ub,m,None,None,None))
    print("n,p,tilt",n,p,slope,"best integer incumbent and its polynomial:",
          max(vals,key=lambda v:v[0]),"global dual upper",max(v[1] for v in vals),
          "upper by group size",[round(v[1],5) for v in vals],flush=True)

for n,p,t in [(10,.375,1.6),(12,.375,1.6),(16,.25,3.8),(20,.375,2.)]:
    support(n,p,t,1.8)
```
