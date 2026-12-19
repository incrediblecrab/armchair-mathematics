```python
from itertools import combinations
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import minimize

# All complete four-partite graphs with one complete bipartite rectangle deleted.
# Types 0,1 are in part A; types 2,3 in B; remove rectangle 1--3.
# Zero bag sizes also allow the three-partite boundary.
part=np.array([0,0,1,1,2,3])
A=(part[:,None]!=part).astype(np.int64)
A[1,3]=A[3,1]=0
a,b=np.where(np.triu(A,1))
x,y=np.triu_indices(6)
E,P=len(a),len(x)
U=np.zeros((E,6,P,4),dtype=np.int64)
C=np.zeros((E,6),dtype=np.int64)
for e,(i,j) in enumerate(zip(a,b)):
    for k in np.flatnonzero(A[i]&A[j]):
        C[e,k]=1
        adj=A[[i,j,k]]
        d=adj.sum(axis=0)
        known=np.where(d==3,3,adj.argmin(axis=0))
        single=adj.argmax(axis=0)
        assert np.all(d>=1)
        for t,(l,r) in enumerate(zip(x,y)):
            u=U[e,k,t]
            u[0]=4*A[l,r]
            if min(d[l],d[r])>=2:
                u[0]+=4*int(known[l]==known[r])-1
            elif max(d[l],d[r])==1:
                assert single[l]==single[r]
                u[3]=1
            else:
                h,z=(l,r) if d[l]==1 else (r,l)
                # Parameters B,M,Q: 4 times dot with seen-root, missed-root,
                # and self. Dot with fourth is -(B+2M), by simplex centering.
                if known[z]==3: u[1:3]=[-1,-2]
                else: u[1 if known[z]==single[h] else 2]=1

def forms(w):
    w=np.asarray(w,dtype=np.int64).reshape(-1,6)
    n=w.sum(1)
    assert max(n)<=420  # 49*n^6 fits signed 64 bits.
    ew=w[:,a]*w[:,b]
    xy=w[:,x]*w[:,y]*(1+(x!=y))
    t=w@C.T
    S=np.einsum('nk,ekpi->nepi',w,U)
    weights=ew[:,:,None]*xy[:,None,:]
    V=(weights[:,:,:,None]*S).reshape(len(w),-1,4)
    H=V.transpose(0,2,1)@S.reshape(len(w),-1,4)
    H[:,0,0]-=9*n*n*np.sum(ew*t*t,axis=1)
    return H

def actual(w):
    ix=np.flatnonzero(w)
    Q=sp.Matrix((A*w)[np.ix_(ix,ix)].tolist())
    p=Q.charpoly().as_poly()
    lo=hi=F(0)
    for (u,v),m in p.intervals(eps=sp.Rational(1,10**8)):
        u,v=F(u),F(v)
        assert u>=0 or v<=0
        if u>=0:
            lo+=m*u*u
            hi+=m*v*v
    r=len(set(part[ix]))
    if r==4 and not(w[0] or w[2]): r=3
    T=F(sum(map(int,w))**2*(r-1)**2,r*r)
    print("actual r,D interval and charpoly",r,T-hi,T-lo,sp.factor(p.as_expr()),flush=True)

rng=np.random.default_rng(41310)
samples=set()
for n in range(5,19):
    for cuts in combinations(range(n+5),5):
        w=tuple(np.diff((-1,)+cuts+(n+5,))-1)
        if not w[1]*w[3] or not w[4] or w[4]<w[5] or w[:2]>w[2:4]: continue
        if not (w[0] or w[2]): continue
        samples.add(w)
for j in range(22000):
    w=tuple(rng.choice([0,1,1,2,3,5,8,13,21,34,55],6))
    if w[1]*w[3]*w[4] and (w[0] or w[2]): samples.add(w)
W=np.array(sorted(samples),dtype=np.int64)
n=W.sum(1)
W=W[16*np.sum((W@A)*W,axis=1)>=9*n*n]
Hs=np.concatenate([forms(W[i:i+200]) for i in range(0,len(W),200)])
# Normalize only for choosing fit constraints. Exact H are retained.
n=W.sum(1)
scale=W[:,1]*W[:,3]*n**4
H=Hs/scale[:,None,None]
print("eligible rectangle templates",len(W),"zero assignment failures",sum(Hs[:,0,0]>0),flush=True)
# Lower bound allowing arbitrary B,M,Q, before imposing Gram feasibility.
pinv=np.linalg.pinv(H[:,1:,1:],rcond=1e-12)
mins=H[:,0,0]-np.einsum('ni,nij,nj->n',H[:,0,1:],pinv,H[:,0,1:])
best=np.argmax(mins)
print("largest individually minimized scaled excess",mins[best],W[best],flush=True)

def exact_free(i):
    h=sp.Matrix(Hs[i].tolist())
    v=h[1:,1:].gauss_jordan_solve(-h[1:,0])[0]
    v=v.subs({s:0 for s in v.free_symbols})
    lower=(h[0,0]+(h[0,1:]*v)[0])
    w=W[i]
    t=C@w
    den=int(sum(map(int,(w[a]*w[b])*t*t)))
    print("exact arbitrary-dot minimum: bags",w.tolist(),"B,M,Q",list(v),
          "H",h.tolist(),"weighted excess >=",F(lower)/(16*int(w.sum())**2*den),flush=True)
    actual(w)
if mins[best]>1e-8:
    # Prefer the smallest individually impossible instance.
    ids=np.flatnonzero(mins>1e-8)
    i=min(ids,key=lambda i:(sum(W[i]),-mins[i]))
    exact_free(i)
else:
    # Fit a single equivariant vector on every one-seen mask. An orthogonal
    # invariant component permits any Q >= (B^2+2M^2+(B+2M)^2)/4.
    def val(h,p):
        v=np.r_[1.,p[:3]]
        return (h@v)@v
    active=[int(np.argmax(H[:,0,0]))]
    p=np.array([0.,0.,0.,10.])
    for step in range(65):
        h=H[active]
        con=[dict(type='ineq',fun=lambda p:p[3]-val(h,p),
                  jac=lambda p:np.column_stack((-2*(h@np.r_[1.,p[:3]])[:,1:],np.ones(len(h))))),
             dict(type='ineq',fun=lambda p:4*p[2]-p[0]**2-2*p[1]**2-(p[0]+2*p[1])**2,
                  jac=lambda p:np.array([-4*p[0]-4*p[1],-4*p[0]-12*p[1],4.,0.]))]
        opt=minimize(lambda p:p[3],p,jac=lambda p:np.array([0.,0.,0.,1.]),
                     constraints=con,method='SLSQP',options={'ftol':1e-12,'maxiter':500})
        p=opt.x
        vals=val(H,p)
        j=int(np.argmax(vals))
        if vals[j]<=p[3]+1e-8 or j in active: break
        active.append(j)
    print("fit B,M,Q and minimax excess",p.tolist(),"global max",max(vals),"status",opt.message,flush=True)
    for i in active:
        if val(H[i:i+1],p)[0]>=p[3]-1e-6:
            print("binding bags",W[i].tolist(),"H",Hs[i].tolist(),flush=True)
    if p[3]>1e-7:
        actual(W[j])
    else:
        B,M=map(lambda z:F(float(z)).limit_denominator(64),p[:2])
        Q0=(B*B+2*M*M+(B+2*M)**2)/4
        Q=max(Q0,F(float(p[2])).limit_denominator(256))
        from math import lcm
        den=lcm(B.denominator,M.denominator,Q.denominator)
        v=np.array([den,int(B*den),int(M*den),int(Q*den)],dtype=object)
        exact=(Hs.astype(object)@v)@v
        print("rational fit B,M,Q",B,M,Q,"exact positives",sum(exact>0),flush=True)
        if np.any(exact>0):
            j=np.flatnonzero(exact>0)[0]
            print("first failed rounded fit",W[j].tolist(),flush=True)
            actual(W[j])
```
