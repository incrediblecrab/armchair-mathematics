```python
from math import comb, prod, lcm, factorial
from itertools import product, combinations
from collections import Counter
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

# Mark a coordinate BEFORE symmetrizing the two-point extension.
# Fixing that coordinate to +1 identifies the antipodal quotient with
# the whole 15-cube. The chart function has (not necessarily odd) degree
# <=7. Its complete 16-layer histogram is determined by the one-mark type.
start=time.monotonic()
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,k,h):
    return sum((-1)**i*C(h,i)*C(n-h,k-i) for i in range(k+1))
def scaled(M):
    q=int(sp.ilcm(1,1,*(sp.denom(v) for v in M)))
    return np.array(q*M,dtype=np.int64),q
D=(1,3,5,7)
T=sp.Matrix([[K(16,j,d) for d in D] for j in range(9)])
R=sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()
M=sp.Matrix([[K(14,j-1,d-1) for d in D] for j in range(1,9)])
profiles=[(85,15,n) for n in range(114,120)]+[(85,16,n) for n in range(116,121)]
def types(k,n1,n2):
    A=R*sp.Matrix([sp.Rational(k,32),-1,2*n1-16,2*n2-120])
    N=np.array([int((C(16,j)+u)/2) for j,u in enumerate(T*A)])
    lo=np.array([max(0,N[j]-C(15,j)) for j in range(1,9)])
    hi=np.array([min(N[j],C(15,j-1)) for j in range(1,9)])
    S=list(min((s for s in combinations(range(8),4) if M[list(s),:].det()),
               key=lambda s:prod(int(hi[i]-lo[i]+1) for i in s)))
    F,q=scaled(M*M[S,:].inv())
    G,g=scaled(M[S,:].inv())
    jN=np.arange(1,9)*N[1:]
    shift=np.array([int(64*d*a) for d,a in zip(D,A)])
    widths=(hi-lo+1)[S]
    B=[]
    for base in range(0,prod(map(int,widths)),16384):
        u=np.arange(base,min(base+16384,prod(map(int,widths))),dtype=np.int64)
        z=np.empty((len(u),4),dtype=np.int64)
        for i in range(4):
            z[:,i]=lo[S[i]]+u%widths[i];u//=widths[i]
        h=16*z-jN[S]
        v=h@F.T+q*jN
        ok=np.all((v%(16*q)==0)&(v>=16*q*lo)&(v<=16*q*hi),axis=1)
        w=g*shift-64*(h@G.T)
        ok&=np.all(w%(16*g)==0,axis=1)
        B.append(v[ok]//(16*q))
    B=np.concatenate(B)
    Z=np.zeros((len(B),16),dtype=np.int64)
    Z[:,0]=N[0]; Z[:,1:9]=N[1:]-B
    for j in range(9,16): Z[:,j]=C(15,j)-B[:,15-j]
    return N,B,Z

n=15; sz=np.array([C(n,i) for i in range(n+1)],dtype=np.int64)
md=lcm(*map(int,sz)); bd=factorial(15)
keys=[(a,b,t) for a in range(16) for b in range(a,16)
      for t in range(max(0,a+b-n),a+1)]
ind={v:i for i,v in enumerate(keys)}
V=len(keys)
def ix(a,b,t): return ind[min(a,b),max(a,b),t]
eq=[]; src=[]
for a in range(16):
    for d in range(8,16):
        for p in range(max(0,d-n+a),min(a,d)+1):
            row=np.zeros(V,dtype=np.int64)
            for i,j in product(range(a+1),range(16-a)):
                row[ix(a,i+j,i)]+=K(a,i,p)*K(n-a,j,d-p)
            eq.append(row//np.gcd.reduce(row));src.append(None)
    for b in range(a,16):
        row=np.zeros(V,dtype=np.int64)
        for t in range(max(0,a+b-n),a+1):
            row[ix(a,b,t)]=C(a,t)*C(n-a,b-t)
        eq.append(row);src.append((a,b))
eq=np.array(eq)
scale=abs(eq).max(axis=1)
Q=csr_matrix(eq/scale[:,None])
AE=hstack((vstack((Q,-Q)),-np.ones((2*len(eq),1))),format="csr")
aa,bb,tt=np.array(keys).T
H=np.array([C(n,a)*C(a,t)*C(n-a,b-t) for a,b,t in keys])
h1=H//sz[aa]; h2=H//sz[bb]
bdh=bd//H
assert np.all(bdh*H==bd)
diag=(aa==bb)&(tt==aa)
same=(aa==bb)
sr=np.array([(0,0) if z is None else z for z in src])
use=np.array([u is not None for u in src])
def data(Z):
    A=Z[aa]; B=Z[bb]
    Cc=sz[aa]-A; Dd=sz[bb]-B
    e=h1*A; f=h2*B
    l=np.maximum.reduce((np.zeros(V,dtype=np.int64),e+f-H,e-A*Dd,f-Cc*B))
    h=np.minimum.reduce((e,f,A*B-same*A,Cc*Dd-same*Cc-H+e+f))
    l+=same*(l%2);h-=same*(h%2)
    lo=np.where(diag,bd,bdh*(H-2*e-2*f+4*l))
    hi=np.where(diag,bd,bdh*(H-2*e-2*f+4*h))
    mu=(2*Z-sz)*(md//sz)
    bn=use*sz[sr[:,1]]*mu[sr[:,0]]*mu[sr[:,1]]
    return lo,hi,bn

# Exact dual witnesses can be reused across every profile and every marked
# type since eq is independent of the histogram. Round just the nonzero
# multipliers, and audit the resulting linear inequality in Python integers.
pool=[]
def separates(cert,lo,hi,b):
    I,z,L,w=cert
    val=sum(k*int(t) for k,t in zip(z,b[I]))
    up=sum(max(k*int(t),k*int(u)) for k,t,u in zip(w,lo[L],hi[L]))
    return val*bd>up*md**2
def screen(Z):
    lo,hi,b=data(Z)
    if np.any(lo>hi): return "box"
    for cert in reversed(pool):
        if separates(cert,lo,hi,b): return "reused"
    br=b/(md**2*scale.astype(float))
    r=linprog(np.r_[np.zeros(V),1],A_ub=AE,b_ub=np.r_[br,-br],
              bounds=list(zip(lo/bd,hi/bd))+[(0,None)],method="highs")
    if not r.success or r.fun<=1e-9: return "open"
    y=(r.ineqlin.marginals[:len(eq)]-r.ineqlin.marginals[len(eq):])/scale
    y/=abs(y).max()
    for mag in (10**5,10**8,10**11):
        z=np.rint(y*mag).astype(np.int64)
        I=np.flatnonzero(z)
        w=z[I].astype(object)@eq[I]
        J=np.flatnonzero(w)
        cert=I,[int(v) for v in z[I]],J,[int(v) for v in w[J]]
        if separates(cert,lo,hi,b):
            pool.append(cert);return "new"
    return "inconclusive"

def hull(B,N):
    if not len(B): return True
    X=16*B-np.arange(1,9)*N[1:]
    r=linprog(np.zeros(8),A_ub=-X.astype(float),b_ub=-np.ones(len(B)),
              bounds=[(None,None)]*8,method="highs")
    if r.success:
        z=np.rint(r.x/max(abs(r.x))*10**9).astype(np.int64)
        return bool(np.all(X@z>0))
    return False

print("15-cube chart:",V,"pair variables,",len(eq),"equations, denominators",bd,md,flush=True)
for pr in profiles:
    N,B,Z=types(*pr)
    # First handle the rare negative singleton when N1=15. If every
    # candidate for it is excluded the other fifteen marks need no testing.
    groups=[np.flatnonzero(B[:,0]==u) for u in (0,1)]
    live=[]; stats=Counter(); verdict="open"
    for u,I in enumerate(groups):
        need=(16-pr[1],pr[1])[u]
        if not need: continue
        kept=[]
        for i in I:
            if time.monotonic()-start>242:
                verdict="budget";break
            ans=screen(Z[i]);stats[ans]+=1
            if ans in ("open","inconclusive"): kept.append(int(i))
        live.extend(kept)
        if verdict=="budget": break
        if not kept: verdict="excluded: mandatory mark";break
    if verdict=="open" and hull(B[live],N): verdict="excluded: global counts"
    print(pr,"mark type counts",[len(I) for I in groups],dict(stats),
          "remaining tested marks",len(live),verdict,"elapsed",round(time.monotonic()-start,1),flush=True)
    if verdict=="budget": break
```
