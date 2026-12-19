```python
import math
import hashlib
from functools import cache
from itertools import accumulate
import numpy as np

n, stride, N = 10, 46, 4096

def partitions(s, cap):
    if s == 0:
        yield ()
    for i in range(min(s, cap), 0, -1):
        for tail in partitions(s-i, i):
            yield (i,) + tail

parts = list(partitions(n, n))
m = len(parts)
cells = [[(row-j-1, 1+sum(v > j for v in mu[i+1:]))
          for i, row in enumerate(mu) for j in range(row)] for mu in parts]
AH = [(sum(a for a,l in c), sum(l for a,l in c)) for c in cells]
assert max(A+stride*H for A,H in AH) < N
prefix = [list(accumulate(mu+(0,)*(n-len(mu)))) for mu in parts]

# Power sums to Schurs by the beta-number version of Murnaghan--Nakayama.
@cache
def character(beta, rho):
    if not rho:
        return int(beta == tuple(reversed(range(n))))
    r, rest = rho[0], rho[1:]
    ans = 0
    for i, x in enumerate(beta):
        y = x-r
        if y >= 0 and y not in beta:
            nxt = tuple(sorted(beta[:i]+beta[i+1:]+(y,), reverse=True))
            ans += (-1)**sum(y < v < x for v in beta)*character(nxt, rest)
    return ans

X = np.array([[character(tuple((mu+(0,)*n)[j]+n-1-j for j in range(n)), rho)
               for rho in parts] for mu in parts], dtype=np.int64)
z = [math.prod(r**rho.count(r)*math.factorial(rho.count(r)) for r in set(rho))
     for rho in parts]
assert np.array_equal(X.T @ X, np.diag(z))
outer = np.ascontiguousarray((X.T[:,:,None]*X.T[:,None,:]).reshape(m,m*m))
offset = list(accumulate([0]+list(range(m,0,-1))))
rev = np.array([int(f'{i:012b}'[::-1], 2) for i in range(N)])
assert N == 1 << 12

def inverses(a, p):
    return np.fromiter((pow(int(x), -1, p) for x in a), dtype=np.int64, count=len(a))

def recover(p):
    g = 3
    w = pow(g, (p-1)//N, p)
    assert pow(w, N//2, p) == p-1
    qs = np.array([g*pow(w,i,p)%p for i in range(N)], dtype=np.int64)
    E = max(stride*n, max(a+stride*l for c in cells for a,l in c))
    f = np.empty((E+1,N), dtype=np.int64)
    f[0] = 1
    for e in range(1,E+1):
        f[e] = f[e-1]*qs%p
    f = (1-f)%p
    ratios = {r: f[stride*r]*inverses(f[r],p)%p for r in range(1,n+1)}
    weights = np.empty((N,m), dtype=np.int64)
    factors = np.ones((N,m), dtype=np.int64)
    for j,rho in enumerate(parts):
        weights[:,j] = pow(z[j],-1,p)
        for r in rho:
            weights[:,j] = weights[:,j]*ratios[r]%p
        for a,l in cells[j]:
            factors[:,j] = factors[:,j]*f[a+stride*l]%p

    # In descending lexicographic order, G^{-1}=U^T D^{-1} U,
    # where row mu of the unit upper triangular U gives P_mu in Schurs.
    assert int(np.max(np.abs(outer)))*m*(p-1) < 2**63
    values = np.empty((N,offset[-1]), dtype=np.int64)
    for lo in range(0,N,64):
        hi = min(N,lo+64)
        gram = ((weights[lo:hi] @ outer)%p).reshape(hi-lo,m,m)
        for j in range(m):
            row = gram[:,0,:]*inverses(gram[:,0,0],p)[:,None]%p
            values[lo:hi,offset[j]:offset[j+1]] = row*factors[lo:hi,j,None]%p
            gram = (gram[:,1:,1:] - gram[:,1:,0,None]*row[:,None,1:])%p

    # Inverse NTT on the coset 3*<w>, then remove the coset scaling.
    scale = np.array([pow(N,-1,p)*pow(g,-i,p)%p for i in range(N)], dtype=np.int64)
    twiddles = {}
    for j in range(1,13):
        length = 1 << j
        twiddles[length] = np.array([pow(w,-i*(N//length),p)
                                     for i in range(length//2)], dtype=np.int64)
    for left in range(0,offset[-1],64):
        right = min(offset[-1],left+64)
        a = np.ascontiguousarray(values[rev,left:right])
        for length,tw in twiddles.items():
            v = a.reshape(-1,length,right-left)
            mid = length//2
            x = v[:,:mid,:].copy()
            y = v[:,mid:,:]*tw[None,:,None]%p
            v[:,:mid,:] = (x+y)%p
            v[:,mid:,:] = (x-y)%p
        values[:,left:right] = a*scale[:,None]%p
    return values

p, s = 998244353, 469762049
# Thm 2.2: a fixed monomial has at most 2^n n! superfillings;
# extracting a Schur coefficient by the n-variable alternant uses <= n! monomials.
bound = 2**n*math.factorial(n)**2
assert 2*bound < p*s < 2**63
Z = recover(p)
Y = recover(s)
Y -= Z
Y *= pow(p,-1,s)
Y %= s
Y *= p
Z += Y
del Y
Z[Z > p*s//2] -= p*s
assert np.max(np.abs(Z)) <= bound
print("packed numerators:", m, "shapes; max |b_ab| =", int(np.max(np.abs(Z))),
      "SHA256 (degree-major, triangular rows, little-endian i64) =",
      hashlib.sha256(Z.astype('<i8',copy=False).tobytes()).hexdigest(), flush=True)

finite = [0,0,0]
fixed = [0,0,0]
mixed = [0,0,0]
finite_polys = finite_nonzero = dompairs = terms = 0
failures = []
example = []

def signs(v, totals):
    pos = np.count_nonzero(v > 0)
    neg = np.count_nonzero(v < 0)
    totals[0] += pos
    totals[1] += v.size-pos-neg
    totals[2] += neg
    return neg

for j,mu in enumerate(parts):
    A,H = AH[j]
    R = A+1
    block = Z[:,offset[j]:offset[j+1]]
    assert not np.any(block[(np.arange(N)%stride>A)|(np.arange(N)//stride>H)])
    T = block[:(H+1)*stride].reshape(H+1,stride,-1)[:,:R,:]
    assert np.array_equal(T,T[::-1,::-1,:])
    diag = np.zeros((H+1,R),dtype=np.int64)
    diag[0,0] = 1
    for a,l in cells[j]:
        diag[l:,a:] -= diag[:H+1-l,:R-a].copy()
    assert np.array_equal(diag,T[:,:,0])
    keep = [all(x>=y for x,y in zip(prefix[j],prefix[i])) for i in range(j,m)]
    assert not np.any(T[:,:,np.logical_not(keep)])
    targets = [lam for lam,b in zip(parts[j:],keep) if b]
    T = T[:,:,keep].astype(object)
    dompairs += len(targets)
    terms += np.count_nonzero(T)
    samples = {}
    for k in range(1,R+20):
        L = A+k*H
        D = L-n
        C = np.zeros((max(L+1,(H+1)*k),len(targets)),dtype=object)
        for b in range(H+1):
            C[k*b:k*b+R] += T[b]
        for _ in range(n):
            np.cumsum(C,axis=0,out=C)
        assert not np.any(C[D+1:]), ("division remainder",mu,k)
        assert np.array_equal(C[:D+1],C[D::-1])
        if k == 1:
            assert not np.any(C[:,1:])
        if k < R:
            neg = signs(C[:D+1],finite)
            finite_polys += len(targets)
            finite_nonzero += np.count_nonzero(np.any(C[:D+1]!=0,axis=0))
        else:
            samples[k] = C
            neg = np.any(C[:D+1]<0)
        if neg:
            d,i = map(int,np.argwhere(C[:D+1]<0)[0])
            cert = [(a,b,int(T[b,a,i])) for b in range(H+1) for a in range(R)
                    if T[b,a,i] and a+k*b<=d]
            exact = sum(v*math.comb(d-a-k*b+n-1,n-1) for a,b,v in cert)
            assert exact == C[d,i] < 0
            print("COUNTEREXAMPLE mu,lambda,k,d,value =",mu,targets[i],k,d,exact,
                  "contributing (a,b,b_ab) =",cert,flush=True)
            raise SystemExit

    # Ten distinct exact divisions already imply divisibility for every k:
    # the j-th derivative of B(q,q^k) at 1 is polynomial in k of degree <=j.
    hs = np.arange(H+1)
    # For r<R the binomial-sum cutoff is independent of k>=R;
    # samples give all ten Newton coefficients in k-R simultaneously.
    v = np.stack([samples[k][hs[:,None]*k+np.arange(R)] for k in range(R,R+n)])
    for i in range(n):
        if signs(v[0],fixed) and len(failures)<8:
            h,r,t = map(int,np.argwhere(v[0]<0)[0])
            failures.append(("fixed difference",mu,targets[t],h,r,i,int(v[0,h,r,t])))
        if mu == (4,3,2,1):
            example.append(int(v[0,3,2,targets.index((3,3,2,2))]))
        if i+1<n:
            v = np.diff(v,axis=0)

    # For r>=R use u=r-R and v=k-r-1. The cutoff is b<=h, so
    # the binomial sum has total degree <=9 in (u,v).
    grid = np.stack([np.stack([samples[R+u+v+1][hs*(R+u+v+1)+R+u]
                               for v in range(n)]) for u in range(n)])
    for i in range(n):
        v = grid[0]
        for t in range(n-i):
            if signs(v[0],mixed) and len(failures)<8:
                h,col = map(int,np.argwhere(v[0]<0)[0])
                failures.append(("mixed difference",mu,targets[col],h,i,t,int(v[0,h,col])))
            if t+1<n-i:
                v = np.diff(v,axis=0)
        if i+1<n:
            grid = np.diff(grid,axis=0)

print("dominated pairs, nonzero bivariate terms:",dompairs,terms)
print("finite k<R: polynomials, nonzero, zero:",finite_polys,finite_nonzero,finite_polys-finite_nonzero)
print("finite coefficients (+,0,-):",finite)
print("fixed-r Newton entries (+,0,-):",fixed)
print("two-variable Newton entries (+,0,-):",mixed)
print("mu=(4,3,2,1), lambda=(3,3,2,2), d=3k+2: Newton coefficients at k=11:",example)
print("failed difference examples (not counterexamples):",failures)
print("all k certified:",not failures and not finite[2])
```
