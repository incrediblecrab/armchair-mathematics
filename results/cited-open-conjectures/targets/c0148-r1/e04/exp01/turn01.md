```python
import math
from collections import Counter
from functools import lru_cache

import numpy as np
from sympy import nextprime, primitive_root

@lru_cache(None)
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + r for a in range(1, min(n, cap) + 1)
                 for r in parts(n-a, a))

@lru_cache(None)
def character(lam, rho):
    if not rho:
        return int(not lam)
    k, L = rho[0], len(lam)
    beta = {v + L-1-i for i, v in enumerate(lam)}
    ans = 0
    for x in beta:
        y = x-k
        if y < 0 or y in beta:
            continue
        moved = sorted((beta-{x}) | {y}, reverse=True)
        nu = tuple(v for i, z in enumerate(moved) if (v := z-(L-1-i)))
        ans += (-1)**sum(y < u < x for u in beta) * character(nu, rho[1:])
    return ans

def cells(mu):
    return [(v-j-1, 1+sum(w > j for w in mu[i+1:]))
            for i, v in enumerate(mu) for j in range(v)]

def dominates(mu, lam):
    return all(sum(mu[:i]) >= sum(lam[:i]) for i in range(1, len(lam)+1))

def inv_vander(xs, p):
    # Column i contains the coefficients of the ith Lagrange polynomial.
    f = [1]
    for x in xs:
        f = [((f[j-1] if j else 0) - x*(f[j] if j < len(f) else 0)) % p
             for j in range(len(f)+1)]
    cols = []
    for i, x in enumerate(xs):
        a = [0]*len(xs)
        a[-1] = 1
        for j in range(len(xs)-2, -1, -1):
            a[j] = (f[j+1]+x*a[j+1]) % p
        denom = math.prod((x-y) % p for j,y in enumerate(xs) if j != i) % p
        scale = pow(denom, -1, p)
        cols.append([v*scale % p for v in a])
    return np.array(cols, dtype=np.int64).T.copy()

def residue(n, ps, inds, C, zs, hooks, ds, bs, p):
    g = int(primitive_root(p))
    qs = [pow(g, 1+i, p) for i in range(max(ds.values())+1)]
    ts = [pow(g, 101+i, p) for i in range(max(bs.values())+1)]
    grid = sorted({(x,y) for i in inds for x in range(ds[i]+1)
                   for y in range(bs[i]+1)})
    vals = {i: np.empty((ds[i]+1,bs[i]+1,i+1),dtype=np.int64) for i in inds}
    zinv = np.array([pow(z,-1,p) for z in zs], dtype=np.int64)
    Q = np.array([[pow(q,r,p) for r in range(n+1)] for q in qs],dtype=np.int64)
    T = np.array([[pow(t,r,p) for r in range(n+1)] for t in ts],dtype=np.int64)
    TI = np.array([[0]+[pow((1-int(v)) % p,-1,p) for v in row[1:]]
                   for row in T],dtype=np.int64)
    N = max(inds)+1
    for start in range(0,len(grid),24):
        xy = grid[start:start+24]
        u,v = np.array(xy,dtype=np.intp).T
        rat = (1-Q[u])*TI[v] % p
        w = np.empty((len(xy),len(ps)),dtype=np.int64)
        for j,rho in enumerate(ps):
            prod = np.full(len(xy),zinv[j],dtype=np.int64)
            for r in rho:
                prod = prod*rat[:,r] % p
            w[:,j] = prod
        A = ((((w[:,None,:]*C[None,:N,:]) % p) @ C[:N].T) % p
             ).transpose(1,2,0).copy()
        # Triangular Gram elimination. Left of the pivot, store the
        # Schur coefficients of the partially orthogonalized row.
        for j in range(N):
            row = A[j] % p
            inv = np.array([pow(int(a),-1,p) for a in row[j]],dtype=np.int64)
            mult = (A[j+1:,j] % p)*inv % p
            row[j] = 1
            A[j] = row
            A[j+1:,j] = 0
            A[j+1:] -= mult[:,None,:]*row[None,:,:]
        factors = {}
        for i in inds:
            mask = (u <= ds[i]) & (v <= bs[i])
            if not np.any(mask):
                continue
            c = np.ones(len(xy),dtype=np.int64)
            for h in hooks[i]:
                if h not in factors:
                    a,b = h
                    factors[h] = (1-Q[u,a]*T[v,b]) % p
                c = c*factors[h] % p
            vals[i][u[mask],v[mask],:] = (A[i,:i+1].T[mask]*c[mask,None]) % p
    iq = {d:inv_vander(qs[:d+1],p) for d in set(ds.values())}
    it = {b:inv_vander(ts[:b+1],p) for b in set(bs.values())}
    for i in inds:
        x,y,z = vals[i].shape
        tmp = (iq[x-1] @ vals[i].reshape(x,-1) % p).reshape(x,y,z)
        vals[i] = (it[y-1] @ tmp.transpose(1,0,2).reshape(y,-1) % p
                   ).reshape(y,x,z).transpose(1,0,2)
    return vals

primes = [int(nextprime(200000000+1000*i)) for i in range(3)]
known = {(3,3,2),(4,3,1),(4,3,2)}
print("primes",primes,flush=True)
print("Each size: new shapes; nonzero Schur polynomials, positive scalar coefficients,"
      " vanishing leading shapes, largest scalar coefficient (each in m=1,2,3 order).",
      flush=True)

for n in range(1,13):
    ps = parts(n,n)
    inds = [i for i,mu in enumerate(ps)
            if mu[0] > 2 and len(mu)>1 and mu[1]>1 and mu not in known]
    if not inds:
        continue
    C = np.array([[character(lam,rho) for rho in ps] for lam in ps],dtype=np.int64)
    zs = [math.prod(r**v*math.factorial(v) for r,v in Counter(rho).items())
          for rho in ps]
    fact = math.factorial(n)
    assert np.array_equal((C*np.array([fact//z for z in zs])) @ C.T,
                          fact*np.eye(len(ps),dtype=np.int64))
    hooks = {i:cells(ps[i]) for i in inds}
    ds = {i:sum(a for a,b in hooks[i]) for i in inds}
    bs = {i:sum(b for a,b in hooks[i]) for i in inds}
    # Deterministic bound BEFORE specialization/division: a Vandermonde
    # extraction in n variables has at most n! monomials, and each fixed
    # content admits at most n! unsigned fillings and 2^n sign assignments
    # in (2.5). Thus CRT recovers integer bivariate coefficients uniquely.
    height = 2**n*fact**2
    M, coeff = 1, {}
    for p in primes:
        assert len(ps)*p*p < 2**63-1
        vals = residue(n,ps,inds,C,zs,hooks,ds,bs,p)
        for i in inds:
            r = vals[i].astype(object)
            if M == 1:
                coeff[i] = r
            else:
                coeff[i] += M*((r-coeff[i])*pow(M,-1,p) % p)
        M *= p
        if M > 2*height:
            break
    assert M > 2*height
    nz,pos,dead,mx = ([0]*3 for _ in range(4))
    flags = []
    for i in inds:
        mu,D,B = ps[i],ds[i],bs[i]
        J = coeff.pop(i)
        J[J>M//2] -= M
        assert np.max(np.abs(J)) <= height
        # Independent check on the whole bivariate diagonal from (1.1).
        diag = np.zeros((D+1,B+1),dtype=np.int64)
        diag[0,0] = 1
        for a,b in hooks[i]:
            diag[a:,b:] -= diag[:D+1-a,:B+1-b].copy()
        assert np.array_equal(J[:,:,i],diag)
        for j in range(i):
            if not dominates(mu,ps[j]):
                assert not np.any(J[:,:,j])
        for h,m in enumerate((1,2,3)):
            f = np.zeros((D+m*B+1,i+1),dtype=object)
            for b in range(B+1):
                s = m*(B-b)
                f[s:s+D+1] += J[:,b,:]
            for _ in range(n):
                assert not np.any(np.sum(f,axis=0)), (mu,m,"nonzero remainder")
                f = -np.cumsum(f[:-1],axis=0)
            support = np.any(f!=0,axis=0)
            nz[h] += int(np.count_nonzero(support))
            dead[h] += int(not support[i])
            pos[h] += int(np.count_nonzero(f>0))
            mx[h] = max(mx[h],int(np.max(f)))
            for d,j in np.argwhere(f<0)[:3]:
                flags.append((mu,m,ps[j],int(d),int(f[d,j])))
            if m==1 and mu==(5,4,2,1):
                frontier = [j for j in np.flatnonzero(support)
                            if not any(k>j and dominates(ps[k],ps[j])
                                       for k in np.flatnonzero(support))]
                for j in frontier:
                    print("n=12 resonance: mu,m,B,lambda,nonzero (degree,value):",
                          mu,m,B,ps[j],[(int(d),int(f[d,j]))
                                       for d in np.flatnonzero(f[:,j])],flush=True)
    print(n,len(inds),nz,pos,dead,mx,"negative flags",flags[:5],flush=True)
    if flags:
        break
```
