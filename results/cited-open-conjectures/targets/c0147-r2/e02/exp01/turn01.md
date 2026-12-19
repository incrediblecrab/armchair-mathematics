```python
from itertools import permutations, islice, accumulate
from functools import cache
from math import comb, factorial, prod
import numpy as np
import sympy as sp

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(min(n, cap), 0, -1)
                 for tail in parts(n-i, i))

@cache
def power_monomial(rho, weight):
    if not rho:
        return int(not weight)
    ans = 0
    for j, x in enumerate(weight):
        if x >= rho[0]:
            w = list(weight)
            w[j] -= rho[0]
            ans += power_monomial(rho[1:], tuple(sorted(filter(None, w), reverse=True)))
    return ans

@cache
def kostka(shape, weight):
    if not weight:
        return int(not shape)
    size = sum(shape) - weight[-1]
    ans = 0
    for sub in parts(size, size):
        if len(sub) <= len(shape) and all(
            shape[i] >= (sub[i] if i < len(sub) else 0)
            >= (shape[i+1] if i+1 < len(shape) else 0)
            for i in range(len(shape))
        ):
            ans += kostka(sub, weight[:-1])
    return ans

def integer_matrix(mat):
    assert all(x.is_Integer for x in mat)
    return np.array([[int(x) for x in row] for row in mat.tolist()], dtype=object)

def signed_layers(mu):
    n = sum(mu)
    shapes = parts(n, n)
    U = sum(comb(w, 2) for w in mu)
    M = sum(i*w for i, w in enumerate(mu))
    H = n + M
    cells = [(i,j) for i in reversed(range(len(mu))) for j in range(mu[i])]
    ix = {c:u for u,c in enumerate(cells)}
    triples = [(u, ix[i,l], ix.get((i-1,j))) for u,(i,j) in enumerate(cells)
               for l in range(j+1,mu[i])]
    desc = [(u, ix[i-1,j], 1+sum(w>j for w in mu[i+1:]))
            for u,(i,j) in enumerate(cells) if i]
    hist = np.zeros((1 << (n-1), U+1, M+1), dtype=np.int64)
    it = permutations(range(n))
    while batch := list(islice(it, 8192)):
        order = np.asarray(batch, dtype=np.int32)
        rank = order.argsort(axis=1)
        mask = sum((order[:,z] > order[:,z+1]).astype(np.int32) << z
                   for z in range(n-1))
        inv = np.zeros(len(batch), dtype=np.int32)
        maj = np.zeros_like(inv)
        for u,v,w in triples:
            odd = rank[:,u] > rank[:,v]
            if w is not None:
                odd ^= (rank[:,u] > rank[:,w]) ^ (rank[:,v] > rank[:,w])
            inv += odd
        for u,w,leg1 in desc:
            maj += leg1*(rank[:,u] > rank[:,w])
        idx = (mask*(U+1) + inv)*(M+1) + maj
        hist += np.bincount(idx, minlength=hist.size).reshape(hist.shape)
    for z in range(n-1):
        bit = 1 << z
        for mask in range(1 << (n-1)):
            if mask & bit:
                hist[mask] += hist[mask ^ bit]
    # A standard filling destandardizes to this weight iff every inverse
    # descent is a boundary between two consecutive letters.
    mono = []
    for weight in shapes:
        mask = sum(1 << (s-1) for s in list(accumulate(weight))[:-1])
        block = hist[mask]
        assert int(block.sum()) == factorial(n)//prod(map(factorial, weight))
        mono.append(block)
    mono = np.array(mono, dtype=object).reshape(len(shapes), -1)

    B = sp.Matrix([[power_monomial(rho, w) for rho in shapes] for w in shapes])
    K = sp.Matrix([[kostka(lam, w) for lam in shapes] for w in shapes])
    scale = factorial(n)
    power = (integer_matrix(scale*B.inv()) @ mono).reshape(-1,U+1,M+1)
    schur_from_power = integer_matrix(K.inv()*B)
    pleth = np.zeros((len(shapes),U+1,H+1), dtype=object)
    for z,rho in enumerate(shapes):
        p = pleth[z]
        p[:,:M+1] = power[z,:,::-1]
        for w in rho:
            p[:,w:] -= p[:,:-w].copy()
    layers = (schur_from_power @ pleth.reshape(len(shapes),-1)).reshape(pleth.shape)
    assert np.all(layers % scale == 0)
    layers //= scale

    # (1.1) and unitriangularity give this entire diagonal Schur coefficient.
    diag = np.zeros((U+1,H+1), dtype=object)
    diag[0,0] = 1
    for i,j in cells:
        arm, leg1 = mu[i]-1-j, 1+sum(w>j for w in mu[i+1:])
        diag[arm:,leg1:] -= diag[:U+1-arm,:H+1-leg1].copy()
    assert np.array_equal(layers[shapes.index(mu)], diag)

    # Vanishing of all terms of total order < n at (1,1) proves polynomial
    # divisibility after t=q^k for every k, and hence the finite degree bound.
    for u in range(n):
        for v in range(n-u):
            assert np.all(sum(comb(i,u)*comb(h,v)*layers[:,i,h]
                              for i in range(u,U+1) for h in range(v,H+1)) == 0)
    return shapes, U, H, layers

def experiment(mu):
    n = sum(mu)
    shapes,U,H,L = signed_layers(mu)
    m = len(shapes)
    def quotient(k):
        p = np.zeros((m,U+k*H+1), dtype=object)
        for h in range(H+1):
            p[:,k*h:k*h+U+1] += L[:,:,h]
        for _ in range(n):
            p = p.cumsum(axis=1)
            assert np.all(p[:,-1] == 0)
            p = p[:,:-1]
        return p

    print("shape, n, U, H, number of Schur targets:", mu,n,U,H,m)
    print("small k: (k, nonzero Schur polynomials, positive coefficients, negative coefficients)")
    for k in range(1,U+1):
        p = quotient(k)
        print((k,int(np.any(p != 0,axis=1).sum()),int((p>0).sum()),int((p<0).sum())))
        for l,d in np.argwhere(p<0)[:5]:
            print("NEGATIVE SMALL (mu,lambda,k,d,value)",mu,shapes[l],k,int(d),p[l,d])

    # Exact values at the triangular Newton nodes. For fixed j all are
    # values of the same degree <= n-1 polynomial, since h <= j iff active.
    nodes = {}
    negative_values = []
    for s in range(n):
        k = U+2+s
        p = quotient(k)
        for a in range(s+1):
            b = s-a
            r = U+1+a
            v = np.zeros((m,H+1), dtype=object)
            for j in range(H+1):
                d = j*k+r
                if d < p.shape[1]:
                    v[:,j] = p[:,d]
            nodes[a,b] = v
            for l,j in np.argwhere(v<0):
                negative_values.append((mu,shapes[l],k,int(j)*k+r,v[l,j]))

    diffs = []
    orders = []
    current = nodes
    for u in range(n):
        row = [current[0,b] for b in range(n-u)]
        for v in range(n-u):
            orders.append((u,v))
            diffs.append(row[0])
            row = [y-x for x,y in zip(row,row[1:])]
        current = {(a,b):current[a+1,b]-current[a,b]
                   for a,b in current if a+b<n-1-u}
    D = np.array(diffs,dtype=object)
    assert D.shape == (n*(n+1)//2,m,H+1)
    print("mixed differences (negative,zero,positive):",
          tuple(int(z.sum()) for z in (D<0,D==0,D>0)))
    print("gap polynomials (total, identically zero, positive at origin, with a negative difference):",
          m*(H+1),int(np.all(D==0,axis=0).sum()),int((D[0]>0).sum()),
          int(np.any(D<0,axis=0).sum()))
    print("final j all differences zero:",bool(np.all(D[:,:,H]==0)))
    for label,idx in (("minimum",D.argmin()),("maximum",D.argmax())):
        z,l,j = np.unravel_index(idx,D.shape)
        print(label,"(lambda,j,(u,v),difference):",shapes[l],int(j),orders[z],D[z,l,j])
    for z,l,j in np.argwhere(D<0)[:10]:
        print("negative difference (lambda,j,(u,v),value)",shapes[l],int(j),orders[z],D[z,l,j])
    if np.any(D<0) and not negative_values:
        targets = np.argwhere(np.any(D<0,axis=0))
        for k in range(U+2+n,U+122):
            p = quotient(k)
            for l,j in targets:
                lo,hi = int(j)*k+U+1,(int(j)+1)*k
                for off in np.flatnonzero(p[l,lo:hi]<0)[:1]:
                    d = lo+int(off)
                    negative_values.append((mu,shapes[l],k,d,p[l,d]))
            if negative_values:
                break
    print("negative gap values found (first five):",negative_values[:5],flush=True)

for mu in ((3,3,2),(4,3,2)):
    experiment(mu)
```
