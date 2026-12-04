```python
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from math import gcd, isqrt
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Let the window mixture vary affinely in the projective ray coordinates.
# This allows the pure horizontal endpoint to be tight without forcing its
# particular balance of forward and backward views on nearby directions.
nt=4
I=list(combinations(range(3),2))
W=list(product(I,I,(1,-1),range(-1,nt)))
L=len(W)

@lru_cache(None)
def system(ray):
    k,p,q=[F(x,max(ray)) for x in ray]
    s=k*k/2+p*p+q*q
    N=10**5
    b=isqrt((s*N*N).numerator//(s*N*N).denominator)
    length=F(b+int(b*b<s*N*N),N)
    rows=[]; rhs=[]; eps=[]
    for z,i,j in product(range(nt),range(2),range(2)):
        A,B=F(z,nt),F(z+1,nt)
        def value(t):
            out=[]
            for (l,r),(d,u),f,h in W:
                if not(l<=i<r and d<=j<u):
                    out.append(F(0));continue
                wx=(i==l)*max(0,f*((1-l)*k/2-p))+(i==r-1)*max(0,f*((r-1)*k/2+p))
                wy=(j==d)*max(0,f*((d-1)*k/2-q))+(j==u-1)*max(0,f*((1-u)*k/2+q))
                prob=max(0,min(1,nt*t-h))
                surv=1 if h<0 else (1-prob if f==1 else prob)
                out.append(2*surv*(t*wx+(1-t)*wy)+(h==z)*nt*t*(1-t)*k)
            return out
        U,V,Z=value(A),value((A+B)/2),value(B)
        for t,row in ((A,U),((A+B)/2,[2*y-(x+w)/2 for x,y,w in zip(U,V,Z)]),(B,Z)):
            rows.append(row); rhs.append(length*min(t,1-t))
            eps.append((k+q)*min(t,1-t))
    return np.array(rows,dtype=object),np.array(rhs,dtype=object),np.array(eps,dtype=object)

def solve(cone):
    S=[system(v) for v in cone]
    X=[np.array(s[0],float) for s in S]; H=[np.array(s[1],float) for s in S]
    E=[np.array(s[2],float) for s in S]
    pair=list(combinations(range(3),2))+[(j,j) for j in range(3)]
    A=[]; Y=[]; T=[]
    for i,j in pair:
        M=np.zeros((len(H[0]),3*L))
        M[:,i*L:(i+1)*L]+=X[j]
        M[:,j*L:(j+1)*L]+=X[i]
        A.extend(M);Y.extend(H[i]+H[j]);T.extend(E[i]+E[j])
    A,Y,T=map(np.array,(A,Y,T))
    eq=np.kron(np.eye(3),np.ones(L))
    sol=linprog(np.r_[np.zeros(3*L),-1],A_ub=np.c_[-A,T],b_ub=-Y,
                A_eq=np.c_[eq,np.zeros(3)],b_eq=[1]*3,method='highs')
    if not sol.success: return None,None
    if -sol.fun < -1e-8: return -sol.fun,None
    supp=np.flatnonzero(sol.x[:-1]>1e-8)
    def check(v,D):
        w=[[(int(c%L),F(int(a),D)) for c,a in zip(supp,v) if c//L==i and a>0] for i in range(3)]
        if any(sum(a for _,a in wi)!=1 for wi in w):return None
        def col(i,j):
            return sum(S[i][0][:,s]*a for s,a in w[j])
        for i,j in pair:
            if min(col(i,j)+col(j,i)-S[i][1]-S[j][1])<0:return None
        return w
    for D in (24,96,384,1000,10000,100000):
        v0=D*sol.x[supp]
        # Only optimize rounding of the discovered support. Every result is
        # rechecked with rational arithmetic, including all endpoint ties.
        r=milp(np.zeros(len(supp)),integrality=np.ones(len(supp)),
               bounds=Bounds(np.maximum(0,np.floor(v0)-1),np.ceil(v0)+1),
               constraints=[LinearConstraint(eq[:,supp],D,D),
                            LinearConstraint(A[:,supp],D*Y,np.inf)],
               options={'time_limit':2.})
        if r.x is not None:
            v=np.rint(r.x).astype(int); found=check(v,D)
            if found is not None:return -sol.fun,found
    return -sol.fun,None

def midpoint(a,b):
    v=tuple(i*sum(b)+j*sum(a) for i,j in zip(a,b))
    g=gcd(*v);return tuple(s//g for s in v)
orig=[((1,0,0),(2,1,0),(2,1,1)),((2,1,0),(0,1,0),(2,1,1)),
      ((0,1,0),(0,1,1),(2,1,1))]
last=[((0,1,0),(2,13,1),(1,5,0)),((0,1,0),(0,7,1),(2,13,1))]
for cone in last:
    val,w=solve(cone)
    print("previously unresolved",cone,"margin",val,"exact",bool(w),flush=True)
    if w: print("weights by vertex",w,flush=True)
Q=[(c,0) for c in orig]; leaves=[]; missing=[]
while Q:
    cone,depth=Q.pop(0)
    val,w=solve(cone)
    if w:
        leaves.append((cone,w));print("exact leaf",cone,"margin",val,flush=True)
    elif depth>=4:
        missing.append(cone);print("miss",cone,val,flush=True)
    else:
        pts=[np.array(a)/sum(a) for a in cone]
        _,i,j=max((np.linalg.norm(pts[i]-pts[j]),i,j) for i,j in combinations(range(3),2))
        a,b,c=cone[i],cone[j],cone[3-i-j]
        m=midpoint(a,b);Q.extend([((a,m,c),depth+1),((m,b,c),depth+1)])
print("affine partition:",len(leaves),"certified,",len(missing),"unresolved")
```
