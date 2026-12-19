```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import lcm, prod
import time
import numpy as np
from scipy.optimize import linprog

# At the centroid of the three base arrays, a tight inequality is tight at
# all three. Test whether those inequalities force the ENTIRE real fiber
# into their affine plane. This tests all witness denominators, not just 2.
def slacks(X):
    n, r, k = X.shape
    P = X.cumsum(axis=2)
    Q = X.cumsum(axis=1)
    ballot = (Q-X)[:, :, :-1] - Q[:, :, 1:]
    column = (P-X)[:, :-1, :] - P[:, 1:, :]  # add g_i separately
    return np.concatenate([X.reshape(n,-1), ballot.reshape(n,-1),
                           column.reshape(n,-1)], axis=1)

@cache
def normals(k):
    # Independent coordinates X[i,j] with i<6, 0<j<=i (zero-based).
    # All other entries follow from margins and ballot structural zeros.
    E = []
    for i in range(6):
        for j in range(1, min(k,i+1)):
            x = np.zeros((7,k), dtype=np.int64)
            x[i,j], x[i,0], x[6,j], x[6,0] = 1,-1,-1,1
            E.append(x)
    return slacks(np.stack(E)).T.copy()

def modrank(C, p=1009):
    A = C.copy() % p
    r = 0
    for j in range(A.shape[1]):
        nz = np.flatnonzero(A[r:,j])
        if not len(nz):
            continue
        i = r + nz[0]
        A[[r,i]] = A[[i,r]]
        v = (A[r+1:,j] * pow(int(A[r,j]),-1,p)) % p
        A[r+1:] = (A[r+1:] - v[:,None]*A[r]) % p
        r += 1
    return r

@cache
def plane(k, key):
    N = normals(k)
    mask = np.unpackbits(np.frombuffer(key,dtype=np.uint8))[:len(N)].astype(bool)
    C = np.unique(N[mask], axis=0)
    C = C[C.any(axis=1)]
    if modrank(C) < N.shape[1]-2:
        return "low rank"
    # If C.T w=0 with w strictly positive, then C d>=0 implies C d=0.
    # HiGHS merely suggests w; accept it only after exact integer checks.
    res = linprog(np.ones(len(C)), A_eq=C.T, b_eq=np.zeros(N.shape[1]),
                  bounds=(1,None), method="highs")
    if not res.success:
        return "no verified positive dependence"
    w = [Fraction(float(x)).limit_denominator(100000) for x in res.x]
    den = lcm(*(x.denominator for x in w))
    w = [x.numerator*(den//x.denominator) for x in w]
    if min(w)<=0 or any(sum(v*int(c) for v,c in zip(w,col)) for col in C.T):
        return "dual reconstruction failed"
    return "plane certified"

def initial(a, mu):
    k = len(mu)
    @cache
    def paths(i,q):
        if i == 0:
            return [(q,)] if not any(q) else []
        caps = [x-y for x,y in zip(q, q[1:]+(0,))]
        out = []
        for x in product(*(range(min(a[i-1],v)+1) for v in caps)):
            if sum(x) != a[i-1]:
                continue
            p = tuple(v-w for v,w in zip(q,x))
            out.extend(b+(q,) for b in paths(i-1,p))
        return out
    Q = np.array(paths(7,mu), dtype=np.int64)
    paths.cache_clear()
    return Q

def words(X):
    return "/".join("".join(str(j+1)*int(v) for j,v in enumerate(row)) for row in X)

examples = {}
def test(t,u,v,merged):
    a0 = tuple(sorted((t,t,1,1,1,u,v)))
    mu = (t+2,t+1,2) if merged else (t+2,t+1,u,v)
    k = len(mu)
    Q = initial(a0, mu)
    stats = Counter()
    def visit(a):
        X = np.diff(Q,axis=1)
        S = slacks(X)
        F = -S[:,-6*k:].reshape(-1,6,k).min(axis=2)
        lo = np.maximum(0,np.diff(a))
        widths = tuple(np.array(a[1:])-lo+1)
        idx = np.ravel_multi_index((F-lo).T,widths)
        H = np.bincount(idx,minlength=prod(widths)).reshape(widths)
        for i in range(6):
            H = H.cumsum(axis=i)
        G = np.argwhere(H==3)+lo
        ids = np.nonzero((F[None,:,:] <= G[:,None,:]).all(axis=2))[1].reshape(-1,3)
        T = S[ids].copy()
        T[:,:,-6*k:] += np.repeat(G,k,axis=1)[:,None,:]
        assert (T>=0).all()
        zero = (T==0)
        # One inequality supporting each edge in the barycentric plane:
        # zero at two vertices and strictly positive at the opposite vertex.
        edges = ((~zero) & (zero.sum(axis=1,keepdims=True)==2)).any(axis=2).all(axis=1)
        tight = np.packbits(zero.all(axis=1),axis=1)
        for j,g in enumerate(G):
            ans = plane(k,tight[j].tobytes())
            label = (ans, "three edges" if edges[j] else "missing edge")
            stats[label] += 1
            overlap = bool(np.all(g < a[1:]))
            if label not in examples or (overlap and not examples[label]["overlap"]):
                gg = tuple(map(int,g))
                lam = tuple(sum(gg[i:]) for i in range(7))
                examples[label] = dict(t=t,u=u,v=v,merged=merged,a=a,g=gg,mu=mu,
                    lam=lam,nu=tuple(x+y for x,y in zip(lam,a)),overlap=overlap,
                    B=[words(X[z]) for z in ids[j]])
        for i in range(6):
            if a[i] >= a[i+1]:
                continue
            b = a[:i]+(a[i+1],a[i])+a[i+2:]
            if any(b[j]>b[j+1] for j in range(i)):
                continue
            q,m,r = Q[:,i], Q[:,i+1].copy(), Q[:,i+2]
            U,L = r.copy(),q.copy()
            U[:,1:] = np.minimum(r[:,1:],q[:,:-1])
            L[:,:-1] = np.maximum(q[:,:-1],r[:,1:])
            Q[:,i+1] = U+L-m
            visit(b)
            Q[:,i+1] = m
    visit(a0)
    return stats

cases = [(t,u,v,m) for t in (2,3,4) for u in range(1,t+2) for v in range(1,u+1)
         for m in ((False,True) if u==v==1 else (False,))]
start = time.monotonic()
tot = Counter()
for i,c in enumerate(cases):
    s = test(*c)
    tot.update(s)
    print(i,c,dict(s),"distinct tight masks",plane.cache_info().currsize,flush=True)
    if time.monotonic()-start>235:
        break
print("completed",i+1,"of",len(cases),"totals",dict(tot),"examples",examples)
```
