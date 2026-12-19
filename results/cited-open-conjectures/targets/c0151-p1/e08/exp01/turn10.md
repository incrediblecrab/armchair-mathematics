```python
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
from itertools import combinations_with_replacement
from collections import Counter
import math, time
import numpy as np
import networkx as nx
from scipy import sparse
from scipy.optimize import linprog

# Seek a global disjunction certificate, not a grid check:
# a nonnegative monomial-weighted sum of the deletion and moment gap
# polynomials with nonnegative coefficients and one positive coefficient.
# This suffices at ALL strictly positive weights. LP feasibility is only
# reconnaissance until a rational coefficient check succeeds.
code = "I@T|]ni{W"
A = nx.to_numpy_array(nx.from_graph6_bytes(code.encode()), dtype=int)
t = len(A)
atom = [1 << (4*i) for i in range(t)]
def mons(d):
    return [sum(atom[i] for i in a) for a in combinations_with_replacement(range(t),d)]
M = [mons(i) for i in range(7)]
def mul(a,b):
    c=Counter()
    for i,x in a.items():
        for j,y in b.items(): c[i+j]+=x*y
    return c
N=Counter({i:1 for i in atom})
NP=[{0:1}]
for _ in range(6): NP.append(mul(NP[-1],N))
def sub(a,b,s):
    for i,x in b.items(): a[i]+=s*x
    return a
def polar2(B):
    return {atom[i]+atom[j]:int(B[i,j])*(1+(i!=j)) for i in range(t) for j in range(i,t)}
mask=np.array([[(s>>i)&1 for i in range(10)] for s in range(1024)])
ind=np.flatnonzero(((mask@A)*mask).sum(1)==0)
col={int(s|v) for s in {i|j for i in ind for j in ind} for v in ind}
keep=[s for s in col if not any((s|1<<i) in col for i in range(t) if not s>>i&1)]
D=[]
for s in keep:
    h=mask[s]
    C=A*(1-np.outer(h,h))
    B=4*np.ones_like(A)-6*A-3*C
    D.append(B)
    for a in ind:
        if a&~s: continue
        for b in ind:
            if b&~s or a&b or b<a:continue
            c=s^a^b
            if c<b or c not in ind:continue
            H=mask[[a,b,c]]
            D.append(B-6*H.T@H+2*np.outer(h,h))
for d in ind:
    if (1023^d) not in col:continue
    h=mask[1023^d];C=A*(1-np.outer(h,h))
    B=4*np.ones_like(A)-6*A-3*C
    for k in (3,5,7,9,11,13,15,16):
        D.append(4*64**2*B+81*(64*k*C-k*k*np.ones_like(A)))
D=np.unique(D,axis=0)
D=[polar2(B) for B in D]
# Degree-five moment gaps with fixed integer y and rational u, v=0.
# F=4 h n^4 - 9 h T2 n^2 - 9 sum c_k n^(4-k)(h T_k-Q_k).
# Here h=sum w_i*y_i^2 and Q_k=<y,M^k y>_w, so Q_k/h <= rho(M)^k.
walks=[Counter() for _ in range(5)]
paths=[[] for _ in range(5)]
for root in range(t):
    def go(last,word,k):
        if k>=2:
            paths[k].append((word,root,last))
            if last==root: walks[k][word-atom[root]]+=1
        if k<4:
            for j in np.flatnonzero(A[last]):
                go(int(j),word+atom[j],k+1)
    go(root,atom[root],0)
def moment(y,u):
    h={atom[i]:int(y[i])**2 for i in range(t)}
    p=Counter({i:4*256*c for i,c in mul(h,NP[4]).items()})
    sub(p,mul(mul(h,walks[2]),NP[2]),-9*256)
    for k,c in ((3,32*u),(4,u*u)):
        Q=Counter()
        for word,i,j in paths[k]:Q[word]+=int(y[i])*int(y[j])
        g=sub(Counter(mul(h,walks[k])),Q,-1)
        sub(p,mul(g,NP[4-k]),-9*c)
    return p
rng=np.random.default_rng(11673)
spectral=[]
params=set()
for k in range(36):
    if k==0: w=np.ones(t)
    elif k<18:
        w=np.array([1543,.1,.1,.1,448,1543,3499,2520,448,.1])*np.exp(rng.normal(0,.5,t))
    else:w=rng.dirichlet(np.full(t,.6))
    w=w/w.sum();z=np.sqrt(w)
    eig,Q=np.linalg.eigh(A*np.outer(z,z));a=eig[:-1]
    y=abs(Q[:,-1])/z
    y=tuple(map(int,np.maximum(1,np.rint(8*y/y.max()))))
    params.add((y,round(16*max(0.,-sum(a**3)/sum(a**4)))))
params.update([((1,)*t,u) for u in (32,40,48,56,64)])
for y,u in sorted(params):spectral.append(moment(y,u))
print("certificate generators",len(D),"quadratic,",len(spectral),"degree five",flush=True)

# Work in Bernstein-scaled coordinates. Solve the dual for a nonnegative
# functional separating a desired strictly positive coefficient. The dual
# has only 2002 variables. Add violated column constraints in batches.
d=5
index={a:i for i,a in enumerate(M[d])}
norm=np.array([NP[d][a] for a in M[d]])
def block(polys,k):
    basis=M[d-k]
    keys=M[k]
    ix=np.array([[index[b+a] for a in keys] for b in basis])
    rows=[];cols=[];data=[];starts=[]
    for p in polys:
        co=np.array([p.get(a,0) for a in keys])
        co=co/math.gcd(*map(int,co))
        pos=np.flatnonzero(co)
        starts.append(len(rows))
        rows.append(ix[:,pos].ravel())
        cols.append(np.repeat(np.arange(len(basis))+len(basis)*(len(rows)-1),len(pos)))
        data.append(np.broadcast_to(co[pos],(len(basis),len(pos))).ravel())
    B=sparse.coo_matrix((np.concatenate(data),(np.concatenate(rows),np.concatenate(cols))),
                        shape=(len(index),len(basis)*len(polys))).tocsc()
    return B
H=sparse.hstack([block(D,2),block(spectral,5)],format="csc")
# Exact closed walks sanity check on a random positive integer weight.
wi=np.arange(1,11)
def ev(p):
    return sum(int(c)*math.prod(int(wi[i])**((a>>(4*i))&15) for i in range(t)) for a,c in p.items())
assert all(ev(walks[k])==np.linalg.matrix_power(A*wi,k).trace() for k in (2,3,4))
print("matrix",H.shape,"nnz",H.nnz,flush=True)
B=(sparse.diags(1/norm)@H).tocsc()
smax=np.maximum(1,np.asarray(abs(B).max(axis=0).toarray()).ravel())
B=(B@sparse.diags(1/smax)).T.tocsr()
# Any induced edge plus an isolated vertex is not contained in a complete
# multipartite support. Request a positive coefficient on five such cells.
target=next(q for q in combinations_with_replacement(range(t),5) if len(set(q))==5 and
            any(sum(A[i,j] for i,j in ((a,b),(b,c),(a,c)))==1
                for a in q for b in q for c in q if a<b<c))
idx=index[sum(atom[i] for i in target)]
active=set(range(B.shape[0]-len(spectral),B.shape[0]))
times=time.monotonic()
for it in range(24):
    sel=np.array(sorted(active))
    c=np.ones(len(index));c[idx]=0
    bounds=[(0,None)]*len(index);bounds[idx]=(1,1)
    res=linprog(c,A_ub=B[sel],b_ub=np.zeros(len(sel)),bounds=bounds,method="highs",
                options={"time_limit":min(30,max(2,175-time.monotonic()+times))})
    if not res.success:
        print("iteration",it,"constraints",len(sel),"dual solver status",res.status,res.message,flush=True)
        if res.status==2:
            # Try to extract an integer combination; never accept LP tolerances
            # as a positivity certificate.
            rhs=np.zeros(len(index));rhs[idx]=-1
            r=linprog(np.ones(len(sel)),A_ub=-B[sel].T,b_ub=rhs,bounds=(0,None),method="highs",
                      options={"time_limit":45})
            if r.success:
                keep2=np.flatnonzero(r.x>1e-10)
                cs=sel[keep2]
                raw=r.x[keep2]/smax[cs]
                Hs=H[:,cs].tocsc().astype(np.int64)
                print("primal nonzeros",len(cs),flush=True)
                for scale in (10**5,10**7,10**9):
                    lam=np.rint(raw*scale).astype(np.int64)
                    if int(abs(Hs).max())*int(lam.sum())>=2**62:continue
                    p=Hs@lam
                    print("integer rounding",scale,"min coeff",p.min(),"negative coeffs",
                          np.count_nonzero(p<0),"target",p[idx],flush=True)
                    if p.min()>=0 and p[idx]>0:
                        print("EXACT UNRESTRICTED CERTIFICATE",code,"terms",list(zip(cs.tolist(),lam.tolist())),flush=True)
                        break
        break
    violation=B@res.x
    bad=np.flatnonzero(violation>2e-8)
    print("iteration",it,"active",len(sel),"max violation",float(violation.max()),
          "violated",len(bad),"dual support",int((res.x>1e-8).sum()),flush=True)
    if not len(bad) or time.monotonic()-times>175:break
    for q in bad[np.argsort(violation[bad])[-700:]]:active.add(int(q))
```
