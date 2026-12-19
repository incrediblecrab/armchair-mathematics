```python
import numpy as np
from math import comb
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from sympy import Matrix

Q = 2187
types = [(a,b) for a in range(15) for b in range(a,15-a)]
m = len(types)-1
K = np.empty((m+1,m+1),dtype=np.int64)
for j,(a,b) in enumerate(types):
    P = np.zeros((15,15,3),dtype=np.int64)
    P[0,0,0] = 1
    for s in [0]*(14-a-b)+[1]*a+[2]*b:
        R = P.copy()
        R[1:] += np.roll(P[:-1],s,axis=2)
        R[:,1:] += np.roll(P[:,:-1],2*s,axis=2)
        P = R
    for i,(u,v) in enumerate(types):
        c,d,e = P[u,v]
        K[i,j] = c if j==0 else 2*c-d-e
mu = np.array([2 if a==b!=0 else 1 for a,b in types])
allowed = [i for i,(a,b) in enumerate(types) if i and
           not ({a+2*b,b+2*a} & {14,15})]
cap = np.array([min(1093,comb(14,a)*comb(14-a,b)//int(h))
                for (a,b),h in zip(types,mu)])
lo = np.zeros(len(allowed)+m,dtype=np.int64)
hi = np.r_[cap[allowed],cap[1:]]
# Parameterize exactly all integer primal enumerators of the correct mass.
p = len(allowed)
x = np.zeros(p,dtype=np.int64)
x[-1] = 1093
B = np.vstack((np.eye(p-1,dtype=np.int64),-np.ones(p-1,dtype=np.int64)))
U = K[1:,allowed]
v = K[1:,0]
# On diagonal output types the numerator is automatically even.
assert np.all(U % mu[1:,None]==0) and np.all(v % mu[1:]==0)
U = U//mu[1:,None]
v = v//mu[1:]
ranks = []
for h in range(7):
    power = 3**h
    lhs = U@B
    val = v+U@x
    assert np.all(lhs%power==0) and np.all(val%power==0)
    A = np.column_stack((lhs//power,-val//power))%3
    d = B.shape[1]
    piv = []
    for j in range(d):
        r = len(piv)
        choices = np.flatnonzero(A[r:,j])
        if not len(choices):
            continue
        i = r+choices[0]
        A[[r,i]] = A[[i,r]]
        A[r] = A[r]*A[r,j]%3
        z = A[:,j].copy()
        z[r] = 0
        A = (A-z[:,None]*A[r])%3
        piv.append(j)
    r = len(piv)
    print('3-adic layer',h+1,'rank',r,'inconsistent rows',
          np.count_nonzero(A[r:,-1]),flush=True)
    if np.any(A[r:,-1]):
        raise SystemExit('Exact integral obstruction modulo '+str(3*power))
    ranks.append(r)
    frees = [j for j in range(d) if j not in piv]
    def centered(t):
        return (t+1)%3-1
    x += B[:,piv]@centered(A[:r,-1])
    B[:,frees] += B[:,piv]@centered(-A[:r,frees])
    B[:,piv] *= 3

assert np.all((U@x+v)%Q==0) and np.all((U@B)%Q==0)
z0 = np.r_[x,(U@x+v)//Q]
L = np.vstack((B,(U@B)//Q))
assert z0[p:].sum()==1093 and np.all(L[p:].sum(axis=0)==0)
# Reduce in the joint primal/dual space, emphasizing the rare types.
scale = np.maximum(1,np.rint(90/np.sqrt(hi))).astype(np.int64)
Lred = np.asarray(Matrix((scale[:,None]*L).T).lll(delta=0.76).tolist(),
                  dtype=np.int64).T
assert np.all(Lred%scale[:,None]==0)
L = Lred//scale[:,None]
# Bring the affine origin close to the middle before giving it to MILP.
f = np.rint(np.linalg.lstsq(Lred,scale*(0.1*hi-z0),rcond=None)[0]).astype(np.int64)
z0 += L@f
print('lattice dimension',L.shape[1],'index exponent',sum(ranks),
      'max reduced coefficient',abs(L).max(),flush=True)
np.savez('ternary14_mw_lattice.npz',L=L,z0=z0,hi=hi,allowed=allowed,
         types=types,K=K,mu=mu)
def check(z):
    if z is None:
        return False
    w = z0+L@np.rint(z).astype(np.int64)
    if np.any(w<0) or np.any(w>hi):
        return False
    aa = np.zeros(m+1,dtype=np.int64)
    aa[0] = 1
    aa[allowed] = w[:p]
    bb = np.r_[1,w[p:]]
    assert np.array_equal(K@aa,Q*mu*bb)
    for name,t in [('primal',aa),('dual',bb)]:
        print(name,[(a,b,int(c)) for (a,b),c in zip(types,t) if c])
    return True
res = milp(np.zeros(L.shape[1]),integrality=np.ones(L.shape[1]),
           bounds=Bounds(-np.inf,np.inf),
           constraints=LinearConstraint(L,lo-z0,hi-z0),
           options={'time_limit':155,'mip_rel_gap':0})
print('reduced MILP:',res.message,'verified integral witness:',check(res.x),flush=True)
if not check(res.x):
    # Diagnose small integer ranges in the original coordinates without
    # interpreting a floating-point infeasibility status as a proof.
    Aineq = np.vstack((L,-L))
    bineq = np.r_[hi-z0,z0]
    for i in [*range(p),*range(len(hi)-14,len(hi))]:
        q = linprog(-L[i],A_ub=Aineq,b_ub=bineq,bounds=(None,None))
        if q.success and z0[i]-q.fun<12:
            print('LP upper',('A',types[allowed[i]]) if i<p else
                  ('B',types[i-p+1]),round(z0[i]-q.fun,5))
```
