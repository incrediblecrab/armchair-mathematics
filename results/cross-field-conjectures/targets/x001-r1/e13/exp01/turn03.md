```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog
from itertools import product
from fractions import Fraction as F
from math import lcm
from collections import Counter

rng = np.random.default_rng(261124605)
S = np.array([(1,)+s for s in product((-1,1),repeat=5)])
T = np.array(list(product((-1,1),repeat=6)))
J = np.ones((6,6),dtype=int)
J[3:,3:] = -1
R = np.arange(36).reshape(6,6)
E, rhs = [], []
def eq(pos,neg=(),value=0):
    row=np.zeros(36,dtype=int)
    row[np.asarray(pos,dtype=int).ravel()]+=1
    row[np.asarray(neg,dtype=int).ravel()]-=1
    E.append(row)
    rhs.append(value)
for a,b in product(range(2),repeat=2):
    eq(R[3*a:3*a+3,3*b:3*b+3],value=1)
for i in range(6):
    eq(R[i,:3],R[i,3:])
    eq(R[:3,i],R[3:,i])
E=np.array(E)
rhs=np.array(rhs)

# Every nonconstant triple is a signed singleton-vs-pair binning.
# Bounds involving a constant triple are automatic by consistent marginals;
# exact verification below checks even those omitted bounds.
s=S[(abs(S[:,:3].sum(1))<3)&(abs(S[:,3:].sum(1))<3)]
t=T[(abs(T[:,:3].sum(1))<3)&(abs(T[:,3:].sum(1))<3)]
A=(s[:,None,:,None]*t[None,:,None,:]*J).reshape(-1,36)
assert len(A)==648
edges=[(0,0,1),(1,0,-1),(1,1,1),(0,1,-1)]
loss=np.zeros((6,6),dtype=int)
for a,b,o in edges:
    for i,j in product(range(3),repeat=2):
        loss[3*a+i,3*b+j]=(2-o*(j-i))%3
atoms=[]
for i,k,j,l in product(range(3),repeat=4):
    h=np.zeros((6,6),dtype=int)
    h[i,j]=h[3+k,j]=h[i,3+l]=h[3+k,3+l]=1
    atoms.append(h.ravel())
atoms=np.array(atoms)
assert (atoms@loss.ravel()).min()==2

def matrix(p):
    fs=[F(float(v)).limit_denominator(10000) for v in p]
    D=lcm(*(x.denominator for x in fs))
    P=np.array([int(v*D) for v in fs],dtype=np.int64)
    assert D<1000000 and min(P)>=0 and np.array_equal(E@P,D*rhs)
    N=P.reshape(6,6)*J
    assert np.abs(S@N).sum(1).max()==2*D
    return N,2*D

def unit(x,prev):
    n=np.linalg.norm(x,axis=-1,keepdims=True)
    return np.where(n>1e-13,x/np.maximum(n,1e-100),prev)
def charts(rows,Q):
    return np.array([[s*F(z,Q*Q+sum(i*i for i in k))
                      for z in [Q*Q-sum(i*i for i in k),*[2*Q*i for i in k]]]
                     for s,*k in rows],dtype=object)
def encode(X,Q):
    sg=np.where(X[:,0]>=0,1,-1)
    k=np.rint(Q*(sg[:,None]*X[:,1:])/(1+abs(X[:,:1]))).astype(int)
    return [(int(s),*map(int,row)) for s,row in zip(sg,k)]
def exact(N,d,U,V,Q=16384):
    u,v=encode(U,Q),encode(V,Q)
    H=charts(u,Q).T@N@charts(v,Q)
    return sum(z*z for z in H.ravel())/(d*d),u,v
def spread(X,w):
    return max([0]+[1-float(X[a+i]@X[a+j])**2
                     for a in (0,3) for i,j in ((0,1),(0,2),(1,2))
                     if min(w[a+i],w[a+j])>=.05])

# Replay the strongest split starts found on the seed and the two
# nonintegral invariant vertex orbits, before optimizing unrestricted P.
saved={
2:[
([(1,280),(1,287),(1,-177),(1,9),(1,16),(1,9)],
 [(1,-7),(1,-8),(1,-4),(-1,590),(-1,582),(-1,-256)]),
([(1,483),(1,22),(1,26),(-1,6),(-1,6),(-1,6)],
 [(1,3382),(1,3101),(1,2149),(-1,2112),(-1,2112),(-1,2112)]),
([(1,268),(1,268),(1,-1260),(-1,266),(-1,266),(-1,266)],
 [(-1,769),(-1,769),(-1,2660),(1,772),(1,772),(1,772)])],
3:[
([(1,-44,-201),(1,-52,-224),(-1,-40,-191),(1,119,240),(1,-41,-194),(-1,-45,-205)],
 [(1,-167,-117),(1,-158,-114),(-1,-153,-112),(1,-153,-112),(1,697,188),(-1,-160,-115)]),
([(1,344,560),(1,101,1030),(1,344,560),(-1,347,555),(-1,346,555),(-1,347,555)],
 [(-1,-61,-575),(-1,1602,-808),(-1,1605,-808),(1,-77,-572),(1,-77,-572),(1,-77,-572)]),
([(-1,-2249,636),(-1,-351,49),(-1,-351,49),(-1,-351,50),(-1,-351,50),(-1,-351,50)],
 [(-1,-35,59),(-1,-35,59),(-1,-35,60),(1,-2181,1051),(1,-35,59),(1,-35,59)])]}
rep=[(5,1,1,5,1,1,1,5,1,5,1,1),
     (0,0,2,0,1,1,0,1,1,0,1,1),(0,1,2)*4]
def invariant(q):
    h=np.zeros((6,6))
    for e,(a,b,o) in enumerate(edges):
        for i,j in product(range(3),repeat=2):
            h[3*a+i,3*b+j]=J[3*a+i,3*b+j]*q[3*e+(o*(j-i))%3]/(6*sum(q[:3]))
    return h
base=[invariant(q) for q in rep]
for cap in (None,F(4,3),F(3,2),F(7,4)):
    C=A if cap is None else np.vstack([A,loss.ravel()])
    b=np.full(len(C),2.)
    if cap is not None:
        b[-1]=float(cap)
    for r in (2,3):
        count=Counter()
        denoms=Counter()
        best=None
        bestadv=-np.inf
        bestall=0.
        for start in range(47):
            if start<15:
                m=start%3
                U,V=[charts(x,4096).astype(float) for x in saved[r][m]]
                jitter=(start//3)*.035
                U=unit(U+jitter*rng.normal(size=U.shape),U)
                V=unit(V+jitter*rng.normal(size=V.shape),V)
                H=U.T@base[m]@V
                W=H/np.linalg.norm(H)
            else:
                U=unit(rng.normal(size=(6,r)),0)
                V=unit(rng.normal(size=(6,r)),0)
                sv=np.sort(rng.uniform(.05,1,size=r))[::-1]
                W=np.diag(sv/np.linalg.norm(sv))
            for outer in range(6):
                obj=((U@W@V.T)*J/2).ravel()
                # Remove arbitrary block constants to resolve near-ties better.
                oc=obj.reshape(2,3,2,3)
                c=(oc-oc.mean(axis=(1,3),keepdims=True)).ravel()
                res=linprog(-c/max(1e-10,max(abs(c))),A_ub=C,b_ub=b,
                            A_eq=E,b_eq=rhs,bounds=(0,None),method="highs-ds",
                            options={"primal_feasibility_tolerance":1e-9,
                                     "dual_feasibility_tolerance":1e-9})
                if not res.success:
                    raise RuntimeError(res.message)
                N,d=matrix(res.x)
                l=F(int(abs(N).ravel()@loss.ravel())*2,d)
                assert cap is None or l<=cap
                M=N/d
                projected=float(obj@(2*abs(M)).ravel())
                adv=projected-float((atoms@obj).max())
                bestadv=max(bestadv,adv)
                count['LPs']+=1
                count['single_atoms']+=int(np.count_nonzero(N)==4)
                count['loss_below_2']+=int(l<2)
                count['beats_all_atoms_at_fixed_settings']+=int(adv>1e-8)
                denoms[d//2]+=1
                for inner in range(11):
                    H=U.T@M@V
                    val=float((H*H).sum())
                    bestall=max(bestall,val)
                    sp=min(spread(U,2*abs(M[:,:3]).sum(1)),
                           spread(V,2*abs(M[:3,:]).sum(0)))
                    if (sp>=1/32 and np.count_nonzero(N)>4 and
                            (best is None or val>best[0])):
                        best=(val,N.copy(),int(d),U.copy(),V.copy(),l,sp)
                    if val>1+1e-10:
                        for Q in (16384,10**6,10**9):
                            f,u,v=exact(N,d,U,V,Q)
                            if f>1:
                                print("STRICT: M=N/d",N.tolist(),int(d),
                                      "stereographic Q",Q,"U,V",u,v,
                                      "exact norm squared",f,"classical squared 1",flush=True)
                                raise SystemExit
                    if inner==10:
                        break
                    if start%3!=1 or outer>=3:
                        W=H/max(np.linalg.norm(H),1e-100)
                    U=unit(M@V@W.T,U)
                    V=unit(M.T@U@W,V)
        print("cap,rank",cap,r,"counts",dict(count),"P denominators",dict(denoms),
              "max norm^2",round(bestall,12),"max projected advantage over atoms",round(bestadv,10))
        if best is not None:
            val,N,d,U,V,l,sp=best
            f,u,v=exact(N,d,U,V)
            print("best non-atomic weighted split: exact floor(10^12*norm^2)",
                  (10**12*f.numerator)//f.denominator,
                  "loss",l,"spread",round(sp,5),"N/d",N.tolist(),d,
                  "U,V chart Q=16384",u,v)
        print(flush=True)
```
