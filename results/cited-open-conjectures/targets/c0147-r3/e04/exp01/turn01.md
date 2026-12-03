```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod
import hashlib
import numpy as np
from sympy import nextprime, primitive_root

n = 10

def partitions(s, cap):
    if not s:
        yield ()
    for h in range(min(s, cap), 0, -1):
        for tail in partitions(s-h, h):
            yield (h,) + tail

P = sorted(partitions(n, n))
m = len(P)
assert m == 42
pref = [tuple(accumulate(x + (0,)*(n-len(x)))) for x in P]
dom = np.array([[all(a >= b for a,b in zip(u,v)) for v in pref] for u in pref])
I, J = np.nonzero(dom)
cells = [[(w-j-1, 1+sum(v > j for v in mu[h+1:]))
          for h,w in enumerate(mu) for j in range(w)] for mu in P]
z = [prod(r**c * factorial(c) for r,c in Counter(x).items()) for x in P]

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    l = len(lam)
    beads = tuple(w+l-i-1 for i,w in enumerate(lam))
    ans = 0
    for i,x in enumerate(beads):
        y = x-rho[0]
        if y < 0 or y in beads:
            continue
        moved = sorted(beads[:i]+beads[i+1:]+(y,), reverse=True)
        nu = tuple(w for j,b in enumerate(moved) if (w := b-l+j+1) > 0)
        ans += (-1)**sum(y < b < x for b in beads) * character(nu, rho[1:])
    return ans

X = np.array([[character(lam,rho) for rho in P] for lam in P], dtype=np.int64)
assert np.array_equal(X.T @ X, np.diag(z))

def inverse_vandermonde(nodes, p):
    s = len(nodes)
    V = np.array([[pow(x,h,p) for h in range(s)] for x in nodes], dtype=np.int64)
    E = np.eye(s, dtype=np.int64)
    M = np.column_stack((V,E))
    for h in range(s):
        j = next(j for j in range(h,s) if M[j,h])
        M[[h,j]] = M[[j,h]]
        M[h] = M[h] * pow(int(M[h,h]),-1,p) % p
        f = M[:,h].copy()
        f[h] = 0
        M = (M - f[:,None]*M[h]) % p
    inv = M[:,s:].copy()
    assert np.array_equal(V @ inv % p, E)
    return inv

def reconstruct(p):
    # All modular matrix dot products have length <= 56.
    assert 56*(p-1)**2 < 2**63
    g = int(primitive_root(p))
    qs = [pow(g,h,p) for h in range(1,47)]
    ts = [pow(g,h,p) for h in range(1,57)]
    iq, it = inverse_vandermonde(qs,p), inverse_vandermonde(ts,p)
    tp = np.array([[pow(t,r,p) for r in range(n+1)] for t in ts], dtype=np.int64)
    tw = np.array([[pow(z[j]*prod(1-pow(t,r,p) for r in rho),-1,p)
                    for j,rho in enumerate(P)] for t in ts], dtype=np.int64)
    values = np.empty((46,56,len(I)), dtype=np.int64)
    for h,q in enumerate(qs):
        qp = [pow(q,r,p) for r in range(n+1)]
        qw = np.array([prod(1-qp[r] for r in rho)%p for rho in P], dtype=np.int64)
        w = tw*qw % p
        # s_lambda = sum_rho chi(lambda,rho) p_rho/z_rho; use (2.1).
        G = (((w[:,None,:]*X[None,:,:]) % p) @ X.T) % p
        U = np.broadcast_to(np.eye(m,dtype=np.int64),(56,m,m)).copy()
        for a in range(m-1):
            inv = np.array([pow(int(v),-1,p) for v in G[:,a,a]], dtype=np.int64)
            f = G[:,a+1:,a]*inv[:,None] % p
            sub = G[:,a+1:,a+1:]
            sub -= f[:,:,None]*G[:,a:a+1,a+1:]
            sub %= p
            rows = U[:,a+1:,:a+1]
            rows -= f[:,:,None]*U[:,a:a+1,:a+1]
            rows %= p
        assert np.all(G[:,-1,-1]) and not np.any(U[:,~dom])
        cp = np.ones((56,m), dtype=np.int64)
        for j,cc in enumerate(cells):
            for a,b in cc:
                cp[:,j] = cp[:,j]*((1-qp[a]*tp[:,b])%p) % p
        assert np.all(cp)
        values[h] = U[:,I,J]*cp[:,I] % p
    tc = (it @ values) % p
    out = ((iq @ tc.reshape(46,-1)) % p).reshape(values.shape)
    print("interpolated", p, "on 46 x 56 nonsingular points", flush=True)
    return out

p, s = (int(nextprime(x)) for x in (180_000_000,190_000_000))
bound = 2**n * factorial(n)**2
assert p*s > 2*bound
b0, b1 = reconstruct(p), reconstruct(s)
B = b0 + p*(((b1-b0)*pow(p,-1,s)) % s)
B[B > p*s//2] -= p*s
del b0, b1
bmax = int(np.max(np.abs(B)))
assert bmax <= bound
print("CRT product, coefficient bound, largest |b_ai|:",p*s,bound,bmax)
print("ordered pairs, outside dominance, dominated, nonzero numerators:",
      m*m, m*m-len(I), len(I), int(np.any(B!=0,axis=(0,1)).sum()))
print("SHA256 B[a,i,dominated pair in ascending lex row-major order], little-endian i8:",
      hashlib.sha256(B.astype('<i8',copy=False).tobytes()).hexdigest(), flush=True)

totals = {name:np.zeros(3,dtype=np.int64) for name in ("small","band","gap")}
windows = Counter()
failed = Counter()
actual = []
checkpoints = {((4,3,2,1),(3,2,2,1,1,1),12):57,
               ((5,3,1,1),(3,2,2,1,1,1),13):71}

def tally(name, v):
    neg = int(np.count_nonzero(v < 0))
    nonzero = int(np.count_nonzero(v))
    totals[name] += [nonzero-neg,v.size-nonzero,neg]
    return neg

for h,mu in enumerate(P):
    ids = np.flatnonzero(I == h)
    targets = [P[j] for j in J[ids]]
    A,T = map(sum,zip(*cells[h]))
    b = B[:,:,ids]
    assert not np.any(b[A+1:]) and not np.any(b[:,T+1:])
    b = np.ascontiguousarray(b[:A+1,:T+1].transpose(1,0,2))
    assert np.array_equal(b,b[::-1,::-1])  # simultaneous inversion, n even
    lead = np.zeros((T+1,A+1),dtype=np.int64)
    lead[0,0] = 1
    for a,i in cells[h]:
        lead[i:,a:] -= lead[:T+1-i,:A+1-a].copy()
    assert np.array_equal(b[:,:,targets.index(mu)], lead)

    def quotient(k):
        H = A+k*T-n
        N = max(H+n+1,(T+1)*k)
        f = np.zeros((N,len(ids)),dtype=np.int64)
        assert (T+1)*bmax < 2**63
        for i in range(T+1):
            f[i*k:i*k+A+1] += b[i]
        # Ten formal divisions by 1-q, with arbitrary-precision integers.
        c = f.astype(object)
        for _ in range(n):
            np.cumsum(c,axis=0,out=c)
        assert not np.any(c[H+1:]) and np.array_equal(c[:H+1],c[H::-1])
        return c

    polys = {}
    js = np.arange(T+1)
    for k in range(1,A+12):
        c = quotient(k)
        H = A+k*T-n
        if k == 1:
            assert not np.any(np.delete(c,targets.index(mu),axis=1))
        if k <= A:
            tally("small",c[:H+1])
        else:
            polys[k] = c
        if not actual and np.any(c[:H+1] < 0):
            d,l = map(int,np.argwhere(c[:H+1] < 0)[0])
            actual.append((mu,targets[l],k,d,int(c[d,l])))
        for (u,l,kk),d in checkpoints.items():
            if mu == u and k == kk:
                print("checkpoint mu,lambda,k,d,value:",mu,l,k,d,c[d,targets.index(l)])

    # Fixed r=0,...,A: all ten Newton coefficients in k-(A+1).
    v = np.stack([polys[k][js[:,None]*k + np.arange(A+1)]
                  for k in range(A+1,A+11)])
    badband = np.zeros(v.shape[1:],dtype=bool)
    for order in range(10):
        if tally("band",v[0]):
            badband |= v[0] < 0
        v = np.diff(v,axis=0)

    # Gap points r=A+1+y, k=A+2+x+y, x,y>=0.
    # Only x+y<=9 is needed to extract every mixed difference of total order <=9.
    grid = []
    for x in range(10):
        row = []
        for y in range(10-x):
            k = A+2+x+y
            row.append(polys[k][js*k+A+1+y])
        grid.append(np.stack(row))
    badgap = np.zeros((T+1,len(ids)),dtype=bool)
    for dx in range(10):
        v = grid[0]
        for dy in range(10-dx):
            if tally("gap",v[0]):
                badgap |= v[0] < 0
            v = np.diff(v,axis=0)
        grid = [right-left[:-1] for left,right in zip(grid,grid[1:])]

    windows.update(band=badband.size,gap=badgap.size)
    failed.update(band=int(badband.sum()),gap=int(badgap.sum()))
    if np.any(badband) or np.any(badgap):
        bands = [tuple(map(int,t)) for t in np.argwhere(badband)]
        gaps = [tuple(map(int,t)) for t in np.argwhere(badgap)]
        print("uncertified",mu,"band (j,r,lambda)",[(j,r,targets[l]) for j,r,l in bands[:10]],
              "gap (j,lambda)",[(j,targets[l]) for j,l in gaps[:10]],flush=True)
        for k in range(A+12,A+101):
            if actual:
                break
            c = quotient(k)
            for j,r,l in bands:
                d = j*k+r
                if c[d,l] < 0:
                    actual.append((mu,targets[l],k,d,int(c[d,l])))
                    break
            for j,l in gaps:
                start = j*k+A+1
                hits = np.flatnonzero(c[start:(j+1)*k,l] < 0)
                if hits.size:
                    d = start+int(hits[0])
                    actual.append((mu,targets[l],k,d,int(c[d,l])))
                    break

print("counts (positive, zero, negative):", {k:v.tolist() for k,v in totals.items()})
print("windows:",dict(windows),"uncertified:",dict(failed))
print("actual negative candidates (mu,lambda,k,d,value):",actual)
```
