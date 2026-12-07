```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import product
from fractions import Fraction as F
from math import lcm
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog, minimize

# Target a blind spot in the unrestricted LP search: start with a projected
# objective for which a fractional box strictly beats every joint assignment.
edges = [(0,0,1),(1,0,-1),(1,1,1),(0,1,-1)]
J = np.ones((6,6),dtype=int)
J[3:,3:] = -1
S = np.array([(1,)+x for x in product((-1,1),repeat=5)])
T = np.array(list(product((-1,1),repeat=6)))
atoms = []
for i,k,j,l in product(range(3),repeat=4):
    h = np.zeros((6,6),dtype=int)
    h[i,j]=h[3+k,j]=h[i,3+l]=h[3+k,3+l]=1
    atoms.append(h*J)
atoms = np.array(atoms)
N0 = np.zeros((6,6),dtype=int)
for a,b,o in edges:
    for i,j in product(range(3),repeat=2):
        N0[3*a+i,3*b+j] = J[3*a+i,3*b+j]*((o*(j-i))%3)

# Exact global LP optimum for the initial projection, even without cyclic
# restrictions: simultaneous translation averaging preserves its objective.
# Thus the 297 invariant vertices from turn 1 suffice.
reps=[(0,0,1,0,0,1,0,0,1,1,0,0),
      (0,0,2,0,1,1,0,1,1,0,1,1),(0,1,2)*4]
def orbit(x):
    seen={x}; todo=[x]
    while todo:
        q=np.array(todo.pop()).reshape(4,3)
        gens=[np.roll(q,1,axis=0),q[::-1],q[:,[0,2,1]]]
        for j in (1,2,3):
            t=q.copy()
            t[0]=np.roll(t[0],1); t[j]=np.roll(t[j],-1)
            gens.append(t)
        for t in gens:
            z=tuple(t.ravel().tolist())
            if z not in seen:
                seen.add(z); todo.append(z)
    return seen
vertices=set.union(*(orbit(x) for x in reps))
assert len(vertices)==297
# Each oriented increment k contributes cos(3*pi/4+2*pi*k/3)/(2*sqrt(2)).
# Encode (A+B*sqrt(3))/8 as the rational pair (A,B).
coeff=((-2,0),(1,-1),(1,1))
def value(q):
    h=np.asarray(q).reshape(4,3).sum(0).tolist()
    return tuple(F(sum(v*c[j] for v,c in zip(h,coeff)),sum(q[:3])) for j in (0,1))
def sign_pair(a,b):
    if a*b>=0: return (a+b>0)-(a+b<0)
    return ((a>0)-(a<0))*((a*a>3*b*b)-(a*a<3*b*b))
def best_exact(points):
    winner=None; tied=[]
    for q in points:
        z=value(q)
        c=1 if winner is None else sign_pair(z[0]-winner[0],z[1]-winner[1])
        if c>0: winner,tied=z,[q]
        elif c==0: tied.append(q)
    return winner,len(tied)
print("Exact maxima (A+B*sqrt(3))/8, multiplicities:",
      "all invariant vertices",best_exact(vertices),
      "joint increment vertices",best_exact(orbit(reps[0])),flush=True)

R=np.arange(36).reshape(6,6)
E=[]; rhs=[]
def eq(pos,neg=(),v=0):
    row=np.zeros(36,dtype=int)
    row[np.array(pos,dtype=int).ravel()]+=1
    row[np.array(neg,dtype=int).ravel()]-=1
    E.append(row); rhs.append(v)
for a,b in product(range(2),repeat=2):
    eq(R[3*a:3*a+3,3*b:3*b+3],v=1)
for i in range(6):
    eq(R[i,:3],R[i,3:]); eq(R[:3,i],R[3:,i])
E=np.array(E); rhs=np.array(rhs)
s=S[(abs(S[:,:3].sum(1))<3)&(abs(S[:,3:].sum(1))<3)]
t=T[(abs(T[:,:3].sum(1))<3)&(abs(T[:,3:].sum(1))<3)]
A=(s[:,None,:,None]*t[None,:,None,:]*J).reshape(-1,36)

def lp(C):
    obj=(C*J).reshape(2,3,2,3)
    obj=(obj-obj.mean((1,3),keepdims=True)).ravel()
    res=linprog(-obj/max(1e-12,max(abs(obj))),A_ub=A,b_ub=np.full(len(A),2),
                A_eq=E,b_eq=rhs,bounds=(0,None),method="highs-ds",
                options={"primal_feasibility_tolerance":1e-9,
                         "dual_feasibility_tolerance":1e-9})
    if not res.success: raise RuntimeError(res.message)
    fs=[F(float(z)).limit_denominator(10000) for z in res.x]
    d=lcm(*(z.denominator for z in fs))
    p=np.array([int(z*d) for z in fs],dtype=int)
    assert d<100000 and min(p)>=0 and np.array_equal(E@p,d*rhs)
    N=p.reshape(6,6)*J
    assert np.abs(S@N).sum(1).max()==2*d
    return N,2*d

def chart(X,Q):
    sg=np.where(X[:,0]>=0,1,-1)
    k=np.rint(Q*(sg[:,None]*X[:,1:])/(1+abs(X[:,:1]))).astype(int)
    rows=[(int(s),*map(int,row)) for s,row in zip(sg,k)]
    return rows,np.array([[F(s*z,Q*Q+sum(i*i for i in h))
                           for z in [Q*Q-sum(i*i for i in h),*[2*Q*i for i in h]]]
                          for s,*h in rows],dtype=object)

def exact(N,d,U,V,w,Q):
    u,X=chart(U,Q); v,Y=chart(V,Q); wc,ws=chart(w[None,:],Q)
    H=X.T@N@Y/d
    C=(X*ws[0])@Y.T
    score=sum((N*C).ravel())/d
    atom=max(sum((n*C).ravel())/2 for n in atoms)
    return sum(z*z for z in H.ravel()),score-atom,(u,v,wc)

def sphere(x,r):
    if r==2:
        c,s=np.cos(x[:,0]),np.sin(x[:,0])
        return np.stack((c,s),1),[np.stack((-s,c),1)]
    c,s=np.cos(x[:,0]),np.sin(x[:,0])
    C,S=np.cos(x[:,1]),np.sin(x[:,1])
    return (np.stack((C*c,C*s,S),1),
            [np.stack((-C*s,C*c,0*S),1),np.stack((-S*c,-S*s,C),1)])
def decode(z,r):
    k=r-1
    U,du=sphere(z[:6*k].reshape(6,k),r)
    V,dv=sphere(z[6*k:12*k].reshape(6,k),r)
    W,dw=sphere(z[12*k:][None,:],r)
    return U,V,W[0],du,dv,np.array(dw)[:,0,:]

rng=np.random.default_rng(261124606)
baseA=np.r_[np.arange(3)*2*np.pi/3, 3*np.pi/2+np.arange(3)*2*np.pi/3]
baseB=np.r_[3*np.pi/4+np.arange(3)*2*np.pi/3,5*np.pi/4+np.arange(3)*2*np.pi/3]
for r in (2,3):
    k=r-1
    summaries={}
    events=Counter()
    top={}
    for start in range(9):
        z=np.zeros(13*k)
        z[:6*k:k]=baseA; z[6*k:12*k:k]=baseB; z[12*k]=np.pi/4
        z+=rng.normal(size=z.shape)*(0.006+0.027*start)
        if r==3: z[-1]+=.045
        for gap in (.01,.001,.0001,.00001):
            for outer in range(2):
                U,V,w,*_=decode(z,r)
                N,d=lp((U*w)@V.T)
                M=N/d
                if np.count_nonzero(N)==4:
                    # Return to the genuine fractional branch, not the
                    # unconstrained CHSH-atom optimum.
                    N,d=N0,18
                    M=N/d
                    events["atomic LP proposals"]+=1
                else: events["fractional LP proposals"]+=1
                stack=np.concatenate([M[None],M[None]-atoms/2],axis=0)
                cache=[None,None]
                def evalz(x):
                    if cache[0] is not None and np.array_equal(cache[0],x):
                        return cache[1]
                    U,V,w,du,dv,dw=decode(x,r)
                    C=(U*w)@V.T
                    y=stack.reshape(-1,36)@C.ravel()
                    gu=(stack@V)*w
                    gv=(stack.transpose(0,2,1)@U)*w
                    gw=((stack@V)*U).sum(1)
                    grad=np.concatenate([
                        np.stack([(gu*t).sum(2) for t in du],axis=2).reshape(len(y),-1),
                        np.stack([(gv*t).sum(2) for t in dv],axis=2).reshape(len(y),-1),
                        gw@dw.T],axis=1)
                    cache[:]=[x.copy(),(y,grad)]
                    return y,grad
                res=minimize(lambda x:-evalz(x)[0][0],z,
                             jac=lambda x:-evalz(x)[1][0],method="SLSQP",
                             constraints=[dict(type="ineq",fun=lambda x:evalz(x)[0][1:]-gap,
                                               jac=lambda x:evalz(x)[1][1:])],
                             options={"ftol":1e-11,"maxiter":110})
                y,grad=evalz(res.x)
                if min(y[1:])<gap-1e-7:
                    events["infeasible optimizer endpoints"]+=1
                    continue
                z=res.x
                U,V,w,*_=decode(z,r)
                h2=np.linalg.norm(U.T@M@V)**2
                if gap not in top or h2>top[gap][0]:
                    top[gap]=(h2,N.copy(),int(d),U.copy(),V.copy(),w.copy())
                if h2>1+1e-11:
                    for Q in (10**4,10**6,10**9):
                        f,adv,coords=exact(N,d,U,V,w,Q)
                        if f>1:
                            print("STRICT: N,d",N.tolist(),d,"Q",Q,"charts",coords,
                                  "exact norm squared",f,"classical squared 1",flush=True)
                            raise SystemExit
    print("rank",r,"LP and optimizer counts",dict(events),flush=True)
    for gap,(h2,N,d,U,V,w) in top.items():
        f,adv,coords=exact(N,d,U,V,w,10**6)
        print("required atom advantage",gap,"exact floor(10^12 * norm^2),",
              "floor(10^12 * projected advantage):",int(10**12*f//1),
              int(10**12*adv//1),"M denominator",d,flush=True)
        if gap==min(top):
            print("best small-gap certificate: N",N.tolist(),
                  "U,V,diag(W) charts Q=10^6",coords,flush=True)
```
