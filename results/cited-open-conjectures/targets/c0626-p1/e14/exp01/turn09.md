```python
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
import sympy as sp
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Fully integral split test for 0^m followed by N=30-m distinct nonzero
# sites. Work with the homogeneous code B on the N non-anchor sites.
# A split dual word (a,b) belongs to the original affine dual exactly
# when b is in B^perp and sum(a)+sum(b)=0 mod 3. Thus integer feasibility
# here yields integer coefficients for the whole split enumerator.
start=monotonic()
rng=np.random.default_rng(90719)

def transform(N):
    du=[(a,b,N-a-b) for a in range(N//3+1) for b in range(a,(N-a)//2+1)]
    pr=[(a,b,N-a-b) for a in range(N) for b in range((N-a)//2+1)
        if (N-a-2*b)%3==0]
    I=np.array(du)
    def trace(p):
        u=np.zeros((N+1,N+1),np.int64)
        w=u.copy(); u[0,0]=1
        for j,k in enumerate(p):
            for _ in range(k):
                rot=((u,w),(-w,u-w),(w-u,-u))
                U,W=u.copy(),w.copy()
                U[1:]+=rot[j][0][:-1]; W[1:]+=rot[j][1][:-1]
                U[:,1:]+=rot[-j][0][:,:-1]; W[:,1:]+=rot[-j][1][:,:-1]
                u,w=U,W
        return list(map(int,(2*u-w)[I[:,1],I[:,2]]))
    v=[comb(N,a)*comb(N-a,b) for a,b,c in du]
    M=sp.Matrix([v]+[trace(p) for p in pr]).T
    assert trace((N,0,0))==[2*z for z in v]
    return du,pr,M

def kernels(M):
    n=M.cols
    B=sp.eye(n)
    out={}
    for j in range(7):
        Z=M*B.T
        assert all(z%3**j==0 for z in Z)
        A=np.array([int(z//3**j%3) for z in Z],np.int32).reshape(Z.shape)
        piv=[]
        for k in range(n):
            r=len(piv)
            ii=np.flatnonzero(A[r:,k])
            if not len(ii):continue
            i=r+ii[0]; A[[r,i]]=A[[i,r]]
            A[r]=A[r]*A[r,k]%3
            f=A[:,k].copy(); f[r]=0
            A=(A-f[:,None]*A[r])%3
            piv.append(k)
        K=sp.eye(n)
        other=set(range(n))-set(piv)
        for i,k in enumerate(piv):
            K[k,k]=3
            for t in other:
                K[t,k]=(1-int(A[i,t]))%3-1
        B=(K*B).lll()
        if j>=5:out[j+1]=B.copy()
    return out

def solve(m,d,du,pr,M,B):
    N=30-m; q=3**d
    ix=lambda a,b,c:du.index(tuple(sorted((a,b,c))))
    forbidden={ix(N-2,1,1)}|{ix(N-j,j,0) for j in {1,2,3}|set(range(15-m,16))}
    rows=[(sp.eye(M.cols).row(0),1),(M.row(0),q)]
    rows += [(M.row(i),0) for i in sorted(forbidden)]
    x=sp.zeros(1,M.cols)
    for row,rhs in rows:
        h=list(B*row.T)
        live=[i for i,a in enumerate(h) if a]
        delta=rhs-(row*x.T)[0]
        if not live:
            if delta:return "empty integer fiber",None
            continue
        while len(live)>1:
            k=min(live,key=lambda i:abs(h[i]))
            for i in live:
                if i==k:continue
                z=(2*h[i]+h[k])//(2*h[k])
                if z:
                    B[i,:]=B.row(i)-z*B.row(k)
                    h[i]-=z*h[k]
            live=[i for i in live if h[i]]
        k=live[0]
        if delta%h[k]:return "empty integer fiber",None
        x+=(delta//h[k])*B.row(k)
        B=B[:k,:].col_join(B[k+1:,:]).lll()
    E=M*B.T/q
    assert all(t.is_Integer for t in E)
    z=np.linalg.lstsq(np.array(B.T,float),np.array(x.T,float),rcond=None)[0]
    x-=sp.Matrix([[int(round(t)) for t in z[:,0]]])*B
    y=M*x.T/q
    assert all(t.is_Integer for t in y)
    A=np.array(B.T.col_join(E),float)
    b=-np.array(list(x)+list(y),float)
    active=np.any(A!=0,axis=1)
    if np.any(b[~active]>0):return "negative forced coefficient",None
    A=A[active];b=b[active]
    den=np.linalg.norm(A,axis=1)
    A=A/den[:,None]; b=b/den

    def verify(z):
        h=x+sp.Matrix([[int(t) for t in z]])*B
        if min(h)<0:return None
        numer=M*h.T
        if min(numer)<0:return None
        assert all(t%q==0 for t in numer) and h[0]==1 and sum(h[1:])==q//2
        dual=[int(t//q) for t in numer]
        assert dual[0]==1 and all(dual[i]==0 for i in forbidden)
        # Reconstruct the binary-indicator coefficient in every anchor layer,
        # including after deletion at the anchor. No multiplicity is implicit.
        channels=[comb(m,k)*dual[ix(N-15+k,15-k,0)] for k in range(m+1)]
        assert channels==[0]*(m+1)
        # Verify the full dual mass, both for B and for the expanded affine
        # code. Each fixed b admits exactly 3^(m-1) anchor completions.
        def orbit(p):
            return 1 if p[0]==p[2] else (3 if len(set(p))==2 else 6)
        mass=sum(orbit(p)*a for p,a in zip(du,dual))
        assert mass==3**(N-d) and mass*3**(m-1)==3**(30-d-1)
        return tuple(map(int,h))
    dim=B.rows
    r=linprog(np.r_[np.zeros(dim),-1.],A_ub=np.c_[-A,np.ones(len(b))],
              b_ub=-b,bounds=[(None,None)]*(dim+1),method="highs")
    if not r.success:return "LP unresolved",None
    c=r.x[:-1]
    Z=np.floor(c[:,None]+rng.random((dim,1024))).astype(np.int64)
    Z[:,0]=np.rint(c).astype(np.int64)
    for j in np.flatnonzero(np.min(A@Z-b[:,None],axis=0)>=-1.e-7):
        h=verify(Z[:,j])
        if h is not None:return "exact split witness",h
    z0=Z[:,0]
    r=milp(np.zeros(dim),integrality=np.ones(dim),bounds=Bounds(-np.inf,np.inf),
           constraints=LinearConstraint(A,b-A@z0,np.inf),
           options={"time_limit":5.0,"mip_rel_gap":0.0})
    if r.x is not None:
        h=verify(z0+np.rint(r.x).astype(np.int64))
        if h is not None:return "exact split witness",h
    return "integer search unresolved",None

printed=set()
for m in (8,7,6,5,4,3,2,9,10,11,1):
    if monotonic()-start>240:break
    du,pr,M=transform(30-m)
    bases=kernels(M)
    for d in (7,6):
        s,h=solve(m,d,du,pr,M,bases[d])
        print("anchor",m,"rank",d,"dimensions",M.shape,s,
              "elapsed",round(monotonic()-start,1),flush=True)
        if h is not None and d not in printed:
            printed.add(d)
            print("rebuild: anchor",m,"rank",d,"nonzero entries (profile,count)",
                  [(p,a) for p,a in zip(pr,h[1:]) if a],flush=True)
```
