```python
# Try to realize one of the certified residues as an actual vertex.
# A numerical solver only proposes heights; all acceptance tests are exact.
import itertools, time
from functools import lru_cache
import numpy as np
import sympy as sp
from scipy.optimize import Bounds, LinearConstraint, milp

start = time.monotonic()
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
pts = [(i,j) for i in range(8) for j in range(8-i)]
ip = [p for p in pts if min(*p,7-sum(p))>0]
def add(p,d): return (p[0]+d[0],p[1]+d[1])
def edge(p,q): return tuple(sorted((p,q)))
rows = {}
for p in pts:
    for k in range(3):
        q,u,v = (add(p,D[l%6]) for l in (k,k-1,k+1))
        if all(z in pts for z in (q,u,v)):
            rows[edge(p,q)] = [int(z==p)+int(z==q)-int(z==u)-int(z==v) for z in pts]
edges = sorted(rows)
F = np.array([rows[e] for e in edges],dtype=int)
ii = np.array([pts.index(p) for p in ip])
R = F[:,ii]
hx = [[edges.index(edge(p,add(p,d))) for d in D] for p in ip]
for a,b,c,d,e,f in hx:
    assert np.array_equal(F[a]-F[d],F[c]-F[f]) and np.array_equal(F[a]-F[d],F[e]-F[b])
X = ((np.arange(32768)[:,None]>>np.arange(15))&1).astype(np.int16)
Y = X @ R.T
a,b=7,3137
rr=R@(X[a]+2*X[b])
ell=rr%4
ell[[5,9,22,25,26,33]] += [4,4,4,8,4,4]
witness=[3073,3139,3143,3279]
assert np.all(4*Y[witness]>=rr-ell)
print("independent sample check: minimum margins for four corrections =",
      (4*Y[witness]-rr+ell).min(axis=1).tolist(),flush=True)

# Search the first residue, then some of the formerly unresolved residues.
# A cut from a deficient exact tight set requires a tight row outside its span.
def seek(a,b,trial):
    r=np.zeros(36,dtype=int)
    r[ii]=X[a]+2*X[b]
    rr=F@r
    J=np.flatnonzero(rr%4==0)
    n=len(J)
    upper=64
    lb=np.r_[np.full(36,-np.inf),np.zeros(n)]
    ub=np.r_[np.full(36,np.inf),np.ones(n)]
    for p in [(0,0),(1,0),(0,1)]:
        lb[pts.index(p)]=ub[pts.index(p)]=0
    M=np.zeros((63+n,36+n),dtype=int)
    M[:63,:36]=4*F
    M[63:,:36]=4*F[J]
    M[63:,36:]=upper*np.eye(n,dtype=int)
    constraints=[LinearConstraint(M,np.r_[-rr,np.full(n,-np.inf)],
                                     np.r_[np.full(63,upper)-rr,upper-rr[J]])]
    cuts=set()
    for k in range(trial):
        if time.monotonic()-start>175:return
        # Minimizing the slack favors small partition boundaries.
        obj=np.r_[4*F.sum(axis=0),np.full(n,-0.01)]
        res=milp(obj, integrality=np.ones(36+n),bounds=Bounds(lb,ub),
                 constraints=constraints,options={"time_limit":3.0})
        if res.x is None:return
        H=r+4*np.rint(res.x[:36]).astype(int)
        s=F@H
        if not (np.all(s>=0) and np.all(s<=upper)):return
        tight=np.flatnonzero(s==0)
        T=sp.Matrix(R[tight].tolist()) if len(tight) else sp.zeros(0,15)
        ker=T.nullspace()
        if not ker:
            independent=list(T.T.rref()[1])
            basis=tight[independent]
            det=int(sp.Matrix(R[basis].tolist()).det())
            assert det and np.any(H%2) and np.all(np.delete(H,ii)%4==0)
            return H,r,s,basis,det
        for z in ker:
            outside=tuple(j for j,i in enumerate(J) if (sp.Matrix([R[i].tolist()])*z)[0]!=0)
            if not outside:return
            if outside not in cuts:
                cut=np.zeros(36+n)
                cut[36+np.array(outside)]=1
                constraints.append(LinearConstraint(cut,1,np.inf))
                cuts.add(outside)
    return

found=None
for a,b in [(7,3137),(7,3142),(7,4643),(7,4644),(7,21027),(14,4814)]:
    result=seek(a,b,25)
    if result is not None:
        found=(a,b,*result)
        break
    if time.monotonic()-start>175:break

if found is None:
    print("No explicit realization from this bounded supplementary search; the exhaustive leaf result is unchanged.")
else:
    a,b,H,r,s,basis,det=found
    paths=[[(i,0) for i in range(8)],[(7-i,i) for i in range(8)],[(0,i) for i in range(8)]]
    def boundary(H):
        return [np.diff([H[pts.index(p)]//4 for p in path]) for path in paths]
    lam,mu,nu=boundary(H)
    dx=-int(lam.min()); dy=dx-int(mu.min())
    H+=4*np.array([dx*i+dy*j for i,j in pts])
    lam,mu,nu=boundary(H)
    assert all(min(p)>=0 and np.all(p[:-1]>=p[1:]) for p in (lam,mu,nu))
    assert lam.sum()+mu.sum()==nu.sum() and np.array_equal(F@H,s)
    cert=np.flatnonzero(np.all(4*Y>=F@r-s,axis=1))
    assert len(cert)>=4
    for z in cert[:4]:
        G=(H-r)//4
        G[ii]+=X[z]
        assert np.all(F@G>=0) and all(np.array_equal(u,v) for u,v in zip(boundary(4*G),(lam,mu,nu)))
    print("realized (a,b)",a,b,"lambda,mu,nu",*[p.tolist() for p in (lam,mu,nu)])
    print("4 times the vertex in lexicographic (i,j) order:",H.tolist())
    print("independent zero-slack rhombi:",basis.tolist(),"det:",det)
    print("binary corrections valid on this lift:",len(cert),"first four:",cert[:4].tolist())
print("seconds",round(time.monotonic()-start,1))
```
