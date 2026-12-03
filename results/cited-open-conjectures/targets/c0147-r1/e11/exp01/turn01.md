```python
import hashlib
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod

import numpy as np

n, K, L = 10, 46, 4096
primes = (998244353, 469762049)
bound = 2**n * factorial(n)**2
assert prod(primes) > 2 * bound

def partitions(size, cap):
    if not size:
        yield ()
    for a in range(min(size, cap), 0, -1):
        for rest in partitions(size-a, a):
            yield (a,) + rest

parts = sorted(partitions(n, n))
h = len(parts)
assert h == 42
prefix = np.array([list(accumulate(p + (0,)*(n-len(p)))) for p in parts])
dom = [np.flatnonzero(np.all(prefix <= row, axis=1)) for row in prefix]
cells = [[(w-j-1, 1+sum(v > j for v in mu[i+1:]))
          for i, w in enumerate(mu) for j in range(w)] for mu in parts]
AB = [(sum(a for a,b in c), sum(b for a,b in c)) for c in cells]
assert all(A < K and A+K*B < L for A,B in AB)

# Frobenius expansion s_mu = sum_rho chi(mu,rho) p_rho/z_rho.
# Murnaghan-Nakayama on beta numbers computes the integer characters.
@cache
def character(beads, rho):
    if not rho:
        return 1
    total = 0
    for s in beads:
        t = s-rho[0]
        if t < 0 or t in beads:
            continue
        moved = tuple(sorted((set(beads)-{s}) | {t}))
        height = sum(t < b < s for b in beads)
        total += (-1)**height * character(moved, rho[1:])
    return total

chi = np.array([[character(tuple(sorted(
    (mu[i] if i < len(mu) else 0)+n-1-i for i in range(n))), rho)
    for rho in parts] for mu in parts], dtype=np.int64)
z = [prod(r**m * factorial(m) for r,m in Counter(rho).items()) for rho in parts]
assert np.array_equal((chi * np.array([factorial(n)//v for v in z])) @ chi.T,
                      factorial(n)*np.eye(h, dtype=np.int64))
rr, cc = np.tril_indices(h)
products = np.ascontiguousarray((chi[rr]*chi[cc]).T)
offset = np.arange(h+1)*(np.arange(h+1)+1)//2
rev = np.array([int(f"{j:012b}"[::-1], 2) for j in range(L)])

def inv(x, p):
    assert np.all(x % p != 0)
    x = x % p
    y = np.ones_like(x)
    e = p-2
    while e:
        if e & 1:
            y = y*x % p
        x = x*x % p
        e //= 2
    return y

def reconstruct_mod(p):
    omega = pow(3, (p-1)//L, p)
    assert pow(omega, L//2, p) == p-1
    qs = np.array([3*pow(omega,j,p) % p for j in range(L)], dtype=np.int64)
    zi = [pow(v,-1,p) for v in z]
    evals = np.empty((L,len(rr)), dtype=np.int64)
    emax = max(K*n, max(a+K*b for cs in cells for a,b in cs))
    for start in range(0,L,128):
        q = qs[start:start+128]
        w = len(q)
        qp = np.ones((emax+1,w), dtype=np.int64)
        for e in range(1,emax+1):
            qp[e] = qp[e-1]*q % p
        rs = np.arange(1,n+1)
        ratio = (1-qp[rs])*inv(1-qp[K*rs],p) % p
        weights = np.empty((w,h), dtype=np.int64)
        hooks = np.ones((w,h), dtype=np.int64)
        for u,rho in enumerate(parts):
            weights[:,u] = zi[u]
            for r in rho:
                weights[:,u] = weights[:,u]*ratio[r-1] % p
            for a,b in cells[u]:
                hooks[:,u] = hooks[:,u]*(1-qp[a+K*b]) % p

        # Exact (2.1) in the Schur basis; the unmodded dot product fits int64.
        assert (p-1)*int(np.abs(products).max())*h < 2**63
        low = weights @ products % p
        G = np.empty((w,h,h), dtype=np.int64)
        G[:,rr,cc] = low
        G[:,cc,rr] = low
        T = np.tile(np.eye(h,dtype=np.int64), (w,1,1))
        for u in range(h-1):
            mult = G[:,u+1:,u]*inv(G[:,u,u],p)[:,None] % p
            G[:,u+1:,u+1:] -= mult[:,:,None]*G[:,u:u+1,u+1:]
            G[:,u+1:,u+1:] %= p
            T[:,u+1:,:u+1] -= mult[:,:,None]*T[:,u:u+1,:u+1]
            T[:,u+1:,:u+1] %= p
        # T contains the monic orthogonal rows; hooks implement (1.1).
        evals[start:start+w] = T[:,rr,cc]*hooks[:,rr] % p

    twiddles = {}
    length = 2
    while length <= L:
        twiddles[length] = np.array(
            [pow(omega,-j*(L//length),p) for j in range(length//2)],
            dtype=np.int64)[None,:,None]
        length *= 2
    scale = np.array([pow(L,-1,p)*pow(3,-d,p) % p for d in range(L)],
                     dtype=np.int64)[:,None]
    result = []
    for u,(A,B) in enumerate(AB):
        v = evals[rev,offset[u]:offset[u+1]].copy()
        for length,tw in twiddles.items():
            block = v.reshape(L//length,length,u+1)
            half = length//2
            left = block[:,:half].copy()
            right = block[:,half:]*tw % p
            block[:,:half] = (left+right) % p
            block[:,half:] = (left-right) % p
        v = v*scale % p
        ix = K*np.arange(B+1)[:,None]+np.arange(A+1)
        outside = np.ones(L,dtype=bool)
        outside[ix] = False
        assert not np.any(v[outside])
        result.append(v[ix])
    return result

mods = [reconstruct_mod(p) for p in primes]
p1,p2 = primes
M = p1*p2
crt_inv = pow(p1,-1,p2)
digest = hashlib.sha256()
counts = {g:[0,0,0] for g in ("direct", "fixed", "variable")}
bad_diffs = []
max_abs = 0
num_terms = 0
example = None

def tally(v, group):
    positive = int(np.count_nonzero(v > 0))
    negative = int(np.count_nonzero(v < 0))
    c = counts[group]
    c[0] += positive
    c[1] += v.size-positive-negative
    c[2] += negative
    return negative

for u,mu in enumerate(parts):
    A,B = AB[u]
    v1,v2 = mods[0][u],mods[1][u]
    N = v1 + p1*(((v2-v1)*crt_inv % p2))
    N = np.where(N > M//2, N-M, N)
    max_abs = max(max_abs,int(np.abs(N).max()))
    assert max_abs <= bound
    assert np.array_equal(N,N[::-1,::-1,:])
    js = dom[u]
    assert js[-1] == u and not np.any(N[:,:,np.setdiff1d(np.arange(u+1),js)])
    diag = np.zeros((B+1,A+1),dtype=np.int64)
    diag[0,0] = 1
    for a,b in cells[u]:
        diag[b:,a:] -= diag[:B+1-b,:A+1-a].copy()
    assert np.array_equal(N[:,:,u],diag)
    N = np.ascontiguousarray(N[:,:,js])
    digest.update(N.astype("<i8",copy=False).tobytes())
    num_terms += int(np.count_nonzero(N))
    N = N.astype(object)
    fixed = []
    variable = [[] for _ in range(n)]
    ms = np.arange(B+1)
    for k in range(1,A+n+1):
        D = A+k*B-n
        size = max(A+k*B+1,(B+1)*k)
        poly = np.zeros((size,len(js)),dtype=object)
        for j in range(B+1):
            poly[k*j:k*j+A+1] += N[j]
        for _ in range(n):
            np.cumsum(poly,axis=0,out=poly)
        assert not np.any(poly[D+1:])
        assert np.array_equal(poly[:D+1],poly[D::-1])
        if k == 1:
            assert not np.any(poly[:,:-1])
        if np.any(poly[:D+1] < 0):
            d,col = map(int,np.argwhere(poly[:D+1] < 0)[0])
            print("NEGATIVE SPECIALIZATION TO RECOMPUTE:",mu,parts[js[col]],k,d,poly[d,col])
            raise SystemExit
        if mu == (4,3,2,1) and k == 2:
            col = list(js).index(parts.index((3,3,2,2)))
            example = (mu,parts[js[col]],k,D,[(d,poly[d,col]) for d in (0,1,2,6,D//2)])
        if k <= A:
            tally(poly[:D+1],"direct")
        else:
            layer = k-A-1
            base = ms*k
            fixed.append(poly[base[:,None]+np.arange(A)])
            for x in range(layer+1):
                variable[x].append(poly[base+A+x])

    # The coefficient at d=mk+r is a polynomial of total degree <=9
    # on each region, by expanding (1-q)^(-10). Its Newton coefficients
    # therefore consist exactly of the forward differences checked below.
    v = np.stack(fixed)
    for a in range(n):
        if tally(v[0],"fixed") and len(bad_diffs)<12:
            m,r,col = map(int,np.argwhere(v[0]<0)[0])
            bad_diffs.append(("fixed",mu,parts[js[col]],m,r,a,v[0,m,r,col],
                              "actual at origin",fixed[0][m,r,col]))
        if a+1 < n:
            v = np.diff(v,axis=0)
    rows = [np.stack(row) for row in variable]
    for b in range(n):
        v = np.stack([row[0] for row in rows])
        for a in range(n-b):
            if tally(v[0],"variable") and len(bad_diffs)<12:
                m,col = map(int,np.argwhere(v[0]<0)[0])
                bad_diffs.append(("variable",mu,parts[js[col]],m,a,b,v[0,m,col],
                                  "actual at origin",variable[0][0][m,col]))
            if a+1 < n-b:
                v = np.diff(v,axis=0)
        rows = [np.diff(row,axis=0) for row in rows[:-1]]

pairs = sum(map(len,dom))
print("sources, dominated pairs, dominance zeros:",h,pairs,h*h-pairs)
print("CRT modulus, signed bound, max observed |N_ij|:",M,bound,max_abs)
print("nonzero numerator entries, SHA256:",num_terms,digest.hexdigest())
print("positive, zero, negative (direct counts use all degrees 0..D):",counts)
print("example (mu,lambda,k,D,degree/coefficient pairs):",example)
print("unresolved negative differences (not counterexamples):",bad_diffs)
print("ALL-k CERTIFICATE PASSED:",all(c[2]==0 for c in counts.values()))
```
