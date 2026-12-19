```python
import math
from collections import Counter
from functools import cache
import numpy as np

n, K, L = 11, 56, 4096
p1, p2 = 998244353, 469762049
assert 4**n * math.factorial(n) < p1*p2

def partitions(s, cap):
    if s == 0:
        yield ()
    else:
        for a in range(1, min(s, cap)+1):
            for rest in partitions(s-a, a):
                yield (a,)+rest

P = sorted(partitions(n, n))
h = len(P)
assert h == 56
prefix = np.cumsum([u+(0,)*(n-len(u)) for u in P], axis=1)
dom = np.all(prefix[:, None, :] >= prefix[None, :, :], axis=2)
src, dst = np.nonzero(dom)
cuts = np.searchsorted(src, np.arange(h+1))
cells = [[(w-j-1, 1+sum(v > j for v in u[i+1:]))
          for i,w in enumerate(u) for j in range(w)] for u in P]
AB = [(sum(a for a,b in c), sum(b for a,b in c)) for c in cells]
assert all(A < K and A+K*B < L for A,B in AB)

# Power-sum to Schur characters: remove a rim hook by moving a beta number.
@cache
def character(beta, rho):
    if not rho:
        return int(beta == tuple(range(n)))
    r = rho[0]
    ans = 0
    for b in beta:
        c = b-r
        if c >= 0 and c not in beta:
            nxt = tuple(sorted((set(beta)-{b}) | {c}))
            sign = (-1)**sum(c < v < b for v in beta)
            ans += sign * character(nxt, rho[1:])
    return ans

betas = [tuple(sorted(n-i-1+w for i,w in enumerate(u+(0,)*(n-len(u)))))
         for u in P]
chi = np.array([[character(beta,rho) for rho in P] for beta in betas],
               dtype=np.int64)
z = [math.prod(r**v * math.factorial(v) for r,v in Counter(rho).items())
     for rho in P]
assert np.array_equal(chi.T @ chi, np.diag(z))
products = (chi[:,None,:]*chi[None,:,:]).reshape(h*h,h)
assert int(np.abs(products).sum(axis=1).max())*(p1-1) < 2**63
print("partitions, dominance zeros, remaining:", h, h*h-len(src), len(src),
      flush=True)

def geometric(a, length, p):
    out = [1]
    for _ in range(1,length):
        out.append(out[-1]*a % p)
    return np.array(out, dtype=np.int64)

def invert(a, p):
    assert np.all(a % p != 0)
    x = a % p
    v = np.ones_like(x)
    e = p-2
    while e:
        if e & 1:
            v = v*x % p
        x = x*x % p
        e >>= 1
    return v

def recover(p):
    root = pow(3,(p-1)//L,p)
    assert pow(root,L//2,p) == p-1
    points = 3*geometric(root,L,p) % p
    data = np.empty((len(src),L), dtype=np.int64)
    factors = [[a+K*b for a,b in c] for c in cells]
    largest = max(K*n, max(map(max,factors)))
    for offset in range(0,L,64):
        q = points[offset:offset+64]
        pw = np.empty((largest+1,len(q)), dtype=np.int64)
        pw[0] = 1
        for e in range(1,largest+1):
            pw[e] = pw[e-1]*q % p
        r = np.arange(1,n+1)
        rat = (1-pw[r])*invert(1-pw[K*r],p) % p
        weights = np.empty((h,len(q)), dtype=np.int64)
        hooks = np.ones_like(weights)
        for u,rho in enumerate(P):
            weights[u] = pow(z[u],-1,p)
            for a in rho:
                weights[u] = weights[u]*rat[a-1] % p
            for e in factors[u]:
                hooks[u] = hooks[u]*(1-pw[e]) % p

        # Schur Gram matrix from (2.1); E accumulates the monic orthogonal rows.
        G = ((products @ weights) % p).reshape(h,h,len(q))
        E = np.zeros_like(G)
        E[np.arange(h),np.arange(h)] = 1
        for i in range(h-1):
            j = i+1
            f = G[j:,i]*invert(G[i,i],p) % p
            G[j:,j:] = (G[j:,j:] - f[:,None,:]*G[i,j:][None,:,:]) % p
            E[j:,:j] = (E[j:,:j] - f[:,None,:]*E[i,:j][None,:,:]) % p
        assert not np.any(E[~dom])
        data[:,offset:offset+len(q)] = E[src,dst]*hooks[src] % p

    # Inverse NTT on the coset 3*<root>, then undo the coset scaling.
    bits = L.bit_length()-1
    rev = np.array([int(f"{i:0{bits}b}"[::-1],2) for i in range(L)])
    tw = geometric(pow(root,-1,p),L,p)
    scale = geometric(pow(3,-1,p),L,p)*pow(L,-1,p) % p
    for lo in range(0,len(src),32):
        hi = min(lo+32,len(src))
        v = np.ascontiguousarray(data[lo:hi,rev])
        for power in range(1,bits+1):
            step = 1 << power
            half = step//2
            g = v.reshape(hi-lo,-1,step)
            left = g[:,:,:half].copy()
            right = g[:,:,half:]*tw[:L//2:L//step] % p
            g[:,:,:half] = (left+right) % p
            g[:,:,half:] = (left-right) % p
        data[lo:hi] = v*scale % p

    out = []
    degrees = np.arange(L)
    for u,(A,B) in enumerate(AB):
        block = data[cuts[u]:cuts[u+1]]
        keep = (degrees % K <= A) & (degrees // K <= B)
        assert not np.any(block[:,~keep])
        out.append(np.ascontiguousarray(block[:,keep].reshape(-1,B+1,A+1)))
    print("recovered modulo", p, flush=True)
    return out

R1, R2 = recover(p1), recover(p2)
N = []
for u,(A,B) in enumerate(AB):
    v = R1[u] + p1*(((R2[u]-R1[u])*pow(p1,-1,p2)) % p2)
    v[v > p1*p2//2] -= p1*p2
    assert 2*int(np.max(np.abs(v))) <= 4**n*math.factorial(n)
    assert np.array_equal(v, -v[:,::-1,::-1])
    diagonal = np.zeros((B+1,A+1),dtype=np.int64)
    diagonal[0,0] = 1
    for a,b in cells[u]:
        diagonal[b:,a:] -= diagonal[:B+1-b,:A+1-a].copy()
    local_dst = dst[cuts[u]:cuts[u+1]]
    assert np.array_equal(v[np.flatnonzero(local_dst == u)[0]],diagonal)
    N.append(v)
del R1, R2
print("nonzero numerator entries, maximum magnitude:",
      sum(np.count_nonzero(v) for v in N), max(int(np.abs(v).max()) for v in N),
      flush=True)

counts = [[0,0,0] for _ in range(3)]  # positive, zero, negative
first_negative = [None]*3
reference = None

def tally(v, kind, u, parameters):
    neg = v < 0
    nneg = np.count_nonzero(neg)
    nz = np.count_nonzero(v)
    counts[kind][0] += nz-nneg
    counts[kind][1] += v.size-nz
    counts[kind][2] += nneg
    if nneg and first_negative[kind] is None:
        idx = tuple(map(int,np.argwhere(neg)[0]))
        lam = P[dst[cuts[u]+idx[0]]]
        first_negative[kind] = (P[u],lam,parameters,idx[1:],int(v[idx]))
        print("first negative, category",kind,first_negative[kind],flush=True)

for u,(A,B) in enumerate(AB):
    num = N[u]
    nr = len(num)
    grid = []
    for k in range(1,A+n+1):
        D = A+k*B-n
        # Python integers: summing eleven times divides by (1-q)^11 exactly.
        v = np.zeros((nr,B*k+A+n),dtype=object)
        for j in range(B+1):
            v[:,j*k:j*k+A+1] += num[:,j,:]
        for _ in range(n):
            np.cumsum(v,axis=1,out=v)
        assert not np.any(v[:,D+1:])
        if k <= A:
            actual = v[:,:D+1]
            assert np.array_equal(actual,actual[:,::-1])
            tally(actual,0,u,("k",k))
        else:
            marks = k*np.arange(B+1)[:,None] + np.arange(A+n)[None,:]
            grid.append(v[:,marks])
        if P[u] == (4,3,2,1,1) and k == 2:
            lam = P.index((3,3,2,2,1))
            ix = np.flatnonzero(dst[cuts[u]:cuts[u+1]] == lam)[0]
            reference = int(v[ix,20])

    # Columns are indexed by (target,m,r); for r<A difference in k only.
    F = np.stack([g[:,:,:A] for g in grid])
    for dy in range(n):
        tally(F[0],1,u,("delta_y",dy))
        if dy+1 < n:
            F = np.diff(F,axis=0)

    # For r=A+x and k=A+1+x+y use the simplex x+y<=10.
    V = np.zeros((n,n,nr,B+1),dtype=object)
    for x in range(n):
        for y in range(n-x):
            V[x,y] = grid[x+y][:,:,A+x]
    for dx in range(n):
        row = V[0,:n-dx]
        for dy in range(n-dx):
            tally(row[0],2,u,("delta_x,delta_y",dx,dy))
            if dy+1 < n-dx:
                row = np.diff(row,axis=0)
        if dx+1 < n:
            V = np.diff(V,axis=0)
    if (u+1)%14 == 0:
        print("sources checked:",u+1,flush=True)

print("counts (positive, zero, negative): finite k; fixed r; variable r:", counts)
print("reference mu=(4,3,2,1,1), lambda=(3,3,2,2,1), k=2, d=20:",reference)
print("first negatives (actual, fixed difference, mixed difference):",first_negative)
```
