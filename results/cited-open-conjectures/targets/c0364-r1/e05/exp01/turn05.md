```python
import itertools, math, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

V=[(i,j) for i in range(9) for j in range(9-i)]
ix={p:k for k,p in enumerate(V)}
I=[p for p in V if min(*p,8-sum(p))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(p,k):
    a,b=D[k%6]; return p[0]+a,p[1]+b
E=[]; ei={}; H=[]
for p in V:
    for k in range(3):
        q,r,t=(nb(p,j) for j in (k,k-1,k+1))
        if all(z in ix for z in (q,r,t)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q))
            row=np.zeros(45,dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(t,-1)): row[ix[z]]=c
            H.append(row)
H=np.array(H); A=H[:,[ix[p] for p in I]]
B=np.zeros((42,84),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6): B[2*j:2*j+2,ei[p,nb(p,k)]]=D[k]
assert not (B@H).any()
blocked=[]
for side in ([(i,0) for i in range(1,8)],[(8-i,i) for i in range(1,8)],
             [(0,8-i) for i in range(1,8)]):
    pairs=[[e for e,z in enumerate(E) if p in z] for p in side]
    blocked.append([sum(1<<e for k,z in enumerate(pairs) if not m>>k&1 for e in z)
                    for m in range(128)])
def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7: return z.astype(np.int64),q
    f=[Fraction(float(a)).limit_denominator(10000) for a in x]
    q=math.lcm(*(a.denominator for a in f))
    return np.array([int(a*q) for a in f],dtype=object),q
def possible(t):
    walls=blocked[0][t[0]]|blocked[1][t[1]]|blocked[2][t[2]]
    J=np.array([i for i in range(84) if not walls>>i&1],dtype=int)
    M=B[:,J]; k=len(J)
    if not M.sum(axis=1).any(): return J
    r=linprog(np.r_[np.zeros(k),-np.ones(k)],A_ub=np.c_[-np.eye(k),np.eye(k)],
              b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros_like(M)],b_eq=np.zeros(42),
              bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert r.success
    x,_=rat(r.x[:k]); y,_=rat(-r.eqlin.marginals); stress=M.T@y
    assert min(x)>=0 and not (M@x).any() and min(stress)>=0
    assert np.all((x>0)!=(stress>0))
    return J[x>0]
def kernel(T):
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    mat=DomainMatrix.from_list(T.tolist(),ZZ)
    K=mat.nullspace().to_Matrix()
    U=[]
    for j in range(K.rows):
        v=list(map(int,K.row(j)))
        U.append(np.array([a//math.gcd(*v) for a in v],dtype=np.int64))
    return np.array(U,dtype=np.int64).reshape(-1,T.shape[1]).T
def reduce_wall(t):
    J=possible(t)
    U=kernel(A[np.setdiff1d(np.arange(84),J)])
    return J,U,A[J]@U
def chambers(P):
    R=P[np.any(P,axis=1)]
    R=R//np.gcd.reduce(abs(R),axis=1)[:,None]
    R=R*np.sign(R[np.arange(len(R)),np.argmax(R!=0,axis=1)])[:,None]
    R=np.unique(R,axis=0)
    ii,jj=np.where(~np.eye(len(R),dtype=bool)); b=R[jj]
    z=np.cross(R[ii],b); w=np.cross(b,z)
    L=z@P.T; M=w@P.T; N=b@P.T
    blocks=[np.where(L!=0,a*L,np.where(M!=0,b*M,c*N))<0
            for a,b,c in itertools.product((-1,1),repeat=3)]
    return np.unique(np.vstack(blocks),axis=0)
def lineality(P):
    if P.shape[1]==2: return np.any(P!=0,axis=1)[None,:]
    R=np.unique(P[np.any(P!=0,axis=1)],axis=0)
    return np.unique(np.any(np.cross(R[:,None,:],P[None,:,:]),axis=2),axis=0)
def close_rules(M,lo):
    C=kernel(M)
    # Equality of coefficient vectors on ker M proves the indicated
    # slack equalities even for anchors on smaller supports.
    uniq,idxs=np.unique(C,axis=0,return_inverse=True)
    assert np.all(np.any(uniq,axis=1))
    vmap={tuple(row):j for j,row in enumerate(uniq.tolist())}
    rules=set()
    for a,b in itertools.combinations_with_replacement(range(len(uniq)),2):
        c=vmap.get(tuple(uniq[a]+uniq[b]))
        if c is not None: rules.add((c,a,b))
    r=np.zeros((len(lo),len(uniq)),dtype=np.int64)
    for j,g in enumerate(idxs): r[:,g]=np.maximum(r[:,g],lo[:,j])
    for step in range(100):
        old=r.copy()
        for c,a,b in rules: r[:,c]=np.maximum(r[:,c],r[:,a]+r[:,b])
        if np.array_equal(old,r): break
    else: raise ArithmeticError("nontermination on positive support")
    return r[:,idxs]
def classify(t,deep=True):
    J,U,P=reduce_wall(t); d=U.shape[1]
    if d not in (2,3): return d,None
    M=B[:,J]
    F=chambers(P) if d==3 else np.zeros((0,len(J)),dtype=bool)
    L=lineality(P)
    Z=np.vstack((F,L)).astype(np.int64)
    needs=-np.array([v for v in itertools.product(range(-3,4),repeat=d) if any(v)])@P.T
    def counts(lo):
        return np.array([int(np.sum(np.all(needs<=r,axis=1))) for r in lo])
    raw=counts(Z); lo=close_rules(M,Z); cheap=counts(lo)
    stats=[]
    # Only use a more expensive dual optimization if the elementary
    # equalities left an unresolved case. Duals give bounds for every
    # chamber at once. No strictly-positive constant row is assumed.
    if deep:
        Z0=lo.copy()
        for i in np.flatnonzero(cheap<3):
            if np.sum(np.all(needs<=lo[i],axis=1))>=3: continue
            for j in np.flatnonzero(np.any(needs>lo[i],axis=0)):
                c=np.zeros(len(J),dtype=np.int64); c[j]=1
                r=linprog(c,A_eq=M,b_eq=np.zeros(42),bounds=list(zip(Z0[i],[None]*len(J))),method='highs')
                assert r.success
                y,q=rat(r.eqlin.marginals); w=q*c-M.T@y
                assert min(w)>=0
                lo[:,j]=np.maximum(lo[:,j],(Z0@w+q-1)//q)
                if np.sum(np.all(needs<=lo[i],axis=1))>=3: break
    end=counts(lo)
    for g in (slice(0,len(F)),slice(len(F),len(Z))):
        stats.append((len(Z[g]),*(int(sum(a[g]<3)) for a in (raw,cheap,end)),
                      int(np.min(end[g],initial=1000))))
    return d,tuple(stats)

ex=[(4,103,103),(5,60,57),(6,83,78),(6,100,87),(6,107,73),
    (8,99,119),(12,81,46),(23,26,97),(26,75,67)]
for t in ex: print("plane, including zero constant rows",t,classify(t),flush=True)

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def canon(t):
    u=tuple(rev[x] for x in t[::-1])
    return min(t,t[1:]+t[:1],t[2:]+t[:2],u,u[1:]+u[:1],u[2:]+u[:2])
def cost1(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cost=list(map(cost1,range(128))); by={}
for i,c in enumerate(cost): by.setdefault(c,[]).append(i)
def cohort(c):
    for a in range(128):
        for b in range(a,128):
            for d in by.get(c-cost[a]-cost[b],()):
                t=(a,b,d)
                if d>=a and t==canon(t): yield t
seq=list(cohort(18))
rng=np.random.default_rng(20261202)
tests=seq[:20]+[seq[i] for i in rng.permutation(len(seq))[:2000]]
start=time.monotonic(); totals=np.zeros((2,4),dtype=np.int64); resolved=Counter()
near=[]
for j,t in enumerate(tests):
    if time.monotonic()-start>235: break
    d,z=classify(t)
    if z is None: continue
    totals+=np.array(z)[:,:4]
    resolved[z[0][3]==0,z[1][3]==0]+=1
    if len(near)<5 and z[0][3]: near.append((t,z))
    if j<12: print("cost18",t,z,flush=True)
print("processed wall patterns",j,"3-d patterns",sum(resolved.values()),
      "(all full-span chambers certified,all lineality>=2 classes certified)",sorted(resolved.items()),
      "rows full-span/lineality, cols total,failed unit,failed equality closure,failed dual closure",
      totals.tolist(),"unresolved examples",near,"seconds",round(time.monotonic()-start,1))
```
