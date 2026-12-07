```python
import itertools as it
from collections import Counter
from fractions import Fraction
from math import lcm
from importlib.util import find_spec
import numpy as np
from scipy.spatial import HalfspaceIntersection

P = 1009
sign = np.array([(1,)+q for q in it.product((-1,1), repeat=5)], dtype=np.int64)
T = (sign[:,None,:,None]*sign[None,:,None,:]).reshape(-1,36)
J = np.ones((6,6), dtype=int)
J[3:,3:] = -1
R = [
    (18, [[2,1,0,2,0,1],[0,2,1,1,2,0],[1,0,2,0,1,2],
          [2,0,1,0,-2,-1],[1,2,0,-1,0,-2],[0,1,2,-2,-1,0]]),
    (10, [[2,0,0,1,0,1],[0,1,1,1,1,0],[0,0,1,0,0,1],
          [1,0,1,0,-1,-1],[1,1,0,-1,0,-1],[0,0,1,-1,0,0]])
]
def echelon(X, prime=P):
    X = np.asarray(X, dtype=np.int64).copy() % prime
    r, piv = 0, []
    for j in range(X.shape[1]):
        idx = np.flatnonzero(X[r:,j])
        if not len(idx):
            continue
        i = r+idx[0]
        X[[r,i]] = X[[i,r]]
        X[r] = X[r]*pow(int(X[r,j]),-1,prime) % prime
        ix = r+1+np.flatnonzero(X[r+1:,j])
        X[ix] = (X[ix] - X[ix,j,None]*X[r]) % prime
        r += 1
        piv.append(j)
    return X[:r],piv

# In the simultaneous-shift fixed subspace let each block entry be
# p_ab[(j-i)%3]/3, where the last difference probability is eliminated.
D = np.zeros((36,12),dtype=int)
for x,y in it.product(range(6),repeat=2):
    D[6*x+y,3*(2*(x//3)+y//3)+(y-x)%3] = J[x,y]
A = np.vstack((T@D,-T@D,-np.eye(12,dtype=int)))
rhs = np.r_[np.full(2*len(T),6),np.zeros(12,dtype=int)]
A = A.reshape(-1,4,3)
rhs = rhs - A[:,:,2].sum(axis=1)
A = (A[:,:,:2]-A[:,:,2,None]).reshape(-1,8)
hs = np.unique(np.c_[A,-rhs],axis=0)
hs = hs[np.any(hs[:,:8]!=0,axis=1)]
assert np.all(hs[:,:8].sum(axis=1)+3*hs[:,8]<0)
vs = HalfspaceIntersection(hs,np.full(8,1/3)).intersections
E = []
I = np.arange(36).reshape(6,6)
for a,b in it.product(range(2),repeat=2):
    E.append(((I//18==a)&((I%6)//3==b)).ravel())
for x in range(6):
    z = np.zeros((6,6),int)
    z[x,:3],z[x,3:] = 1,-1
    E += [z.ravel(),z.T.ravel()]
Q = T * J.ravel()
p3 = list(it.permutations(range(3)))
w = np.array([list(p)+[3+i for i in q] for p in p3 for q in p3])
w = np.vstack((w,w[:,[3,4,5,0,1,2]]))
ind = I[w[:,None,:,None],w[None,:,None,:]].reshape(-1,36)
ind = np.vstack((ind,I.T.ravel()[ind]))
seen = set()
for v in vs:
    f = [Fraction(float(x)).limit_denominator(500) for x in v]
    d = lcm(*(x.denominator for x in f))
    h = np.array([int(d*x) for x in f]).reshape(4,2)
    p = np.c_[h,d-h.sum(axis=1)].ravel()
    key = (d,tuple(p))
    if key in seen: continue
    seen.add(key)
    N = (D@p).reshape(6,6)
    val = T@N.ravel()
    assert p.min()>=0 and max(abs(val))==6*d
    orb = len(np.unique(abs(N).ravel()[ind],axis=0))
    if orb!=1728: continue
    _,pv = echelon(np.vstack((E,Q[abs(val)==6*d],np.eye(36,dtype=int)[N.ravel()==0])))
    if len(pv)==36:
        print("orbit 1728 numerator",N.tolist(),"denominator",6*d,flush=True)
        R.append((6*d,N))
        break
print("fixed-subspace vertices returned",len(vs), "representatives",len(R),flush=True)

ii,jj = np.triu_indices(6)
def sym(a,b):
    return (a[ii]*b[jj]+a[jj]*b[ii])//2
for d,N in R:
    N = np.asarray(N)
    val = sign@N@sign.T
    B = abs(val)==d
    print("d",d,"score histogram",sorted(Counter(abs(val).ravel()).items()),flush=True)
    for k,l in [(1,1),(2,1),(1,2),(2,2)]:
        rows = []
        for i in range(32):
            for j in ([i] if l==1 else range(i,32)):
                ix = np.flatnonzero(B[:,i]&B[:,j])
                if not len(ix): continue
                _,pv = echelon(sign[ix].T)
                aa = sign[ix[pv]]
                V = [sym(a,b) for a,b in it.combinations_with_replacement(aa,2)] if k==2 else aa
                b = sign[i] if l==1 else sym(sign[i],sign[j])
                rows.extend(np.kron(a,b) for a in V)
        X,piv = echelon(rows)
        sa = sign if k==1 else np.array([sym(a,a) for a in sign])
        sb = sign if l==1 else np.array([sym(a,a) for a in sign])
        Z = (sa[:,None,:,None]*sb[None,:,None,:]).reshape(1024,-1)%P
        for x,i in zip(X,piv):
            Z = (Z-Z[:,i,None]*x)%P
        non = np.flatnonzero((~B.ravel()) & (~Z.any(axis=1)))
        print((k,l),"symmetric ambient / rectangular kernel rank mod 1009",
              X.shape[1],len(piv),"nontight sign tensors in kernel mod 1009",
              len(non), "first",non[:1].tolist(),flush=True)
print("optional solvers:",{m:bool(find_spec(m)) for m in ("cvxpy","clarabel","scs","cvxopt","cdd","flint")})
```
