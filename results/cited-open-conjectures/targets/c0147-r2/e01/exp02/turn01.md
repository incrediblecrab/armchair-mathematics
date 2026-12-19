```python
from collections import Counter
from functools import cache
from itertools import accumulate, batched, permutations
from math import ceil, comb, factorial, floor, prod

import numpy as np
import sympy as sp

X = sp.Symbol("x")

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,) + rest

@cache
def assignments(nu, bins):
    # Coefficient of x^bins in p_nu: assign each indexed part to a variable.
    if not nu:
        return int(not any(bins))
    m = nu[0]
    return sum(assignments(nu[1:], bins[:j] + (b-m,) + bins[j+1:])
               for j, b in enumerate(bins) if b >= m)

@cache
def character(beta, nu):
    if not nu:
        return int(beta == tuple(reversed(range(len(beta)))))
    m = nu[0]
    ans = 0
    for j, b in enumerate(beta):
        v = b-m
        if v >= 0 and v not in beta:
            nxt = tuple(sorted(beta[:j] + (v,) + beta[j+1:], reverse=True))
            ans += (-1)**sum(v < c < b for c in beta) * character(nxt, nu[1:])
    return ans

def fixed_content(mu, parts, U, L):
    n = sum(mu)
    cells = [(y,x) for y in reversed(range(len(mu))) for x in range(mu[y])]
    pos = {c:j for j,c in enumerate(cells)}
    triples, desc = [], []
    for u,(y,x) in enumerate(cells):
        w = pos.get((y-1,x), -1)
        triples.extend((u,pos[y,z],w) for z in range(x+1,mu[y]))
        if w >= 0:
            desc.append((u,w,1+sum(row>x for row in mu[y+1:])))
    f = np.zeros((1 << (n-1), U+1, L+1), dtype=np.int64)
    bits = 1 << np.arange(n-1)
    for batch in batched(permutations(range(n)), 8192):
        order = np.array(batch, dtype=np.int16)  # reading positions in label order
        rank = order.argsort(axis=1)
        mask = (order[:,1:] < order[:,:-1]) @ bits
        inv = np.zeros(len(batch), dtype=np.int64)
        maj = np.zeros_like(inv)
        for u,v,w in triples:
            odd = rank[:,u] > rank[:,v]
            if w >= 0:
                odd ^= (rank[:,u] > rank[:,w]) ^ (rank[:,v] > rank[:,w])
            inv += odd
        for u,w,weight in desc:
            maj += weight * (rank[:,u] > rank[:,w])
        idx = (mask*(U+1) + inv)*(L+1) + L-maj
        f += np.bincount(idx, minlength=f.size).reshape(f.shape)
    # A standard filling unstandardizes uniquely to the requested content
    # precisely when each drop in reading position is at a content boundary.
    for bit in bits:
        for mask in range(len(f)):
            if mask & bit:
                f[mask] += f[mask ^ bit]
    M = np.array([f[sum(1 << (a-1) for a in accumulate(lam[:-1]))]
                  for lam in parts], dtype=object)
    for a,row in zip(parts,M):
        assert row.sum() == factorial(n)//prod(map(factorial,a))
    return M

def signed_layers(mu, parts, U, L):
    n, p, H = sum(mu), len(parts), sum(mu)+L
    M = fixed_content(mu, parts, U, L)
    V = sp.Matrix([[assignments(nu, a) for nu in parts] for a in parts])
    scale = factorial(n)
    Vinv = scale*V.inv()
    assert all(v.is_Integer for v in Vinv)
    A = np.array([[int(v) for v in row] for row in Vinv.tolist()], dtype=object)
    power = (A @ M.reshape(p,-1)).reshape(p,U+1,L+1)
    pleth = np.zeros((p,U+1,H+1), dtype=object)
    pleth[:,:,:L+1] = power
    for a,nu in enumerate(parts):
        for m in nu:
            pleth[a,:,m:] -= pleth[a,:,:-m].copy()
    betas = [tuple((a[i] if i<len(a) else 0)+n-1-i for i in range(n))
             for a in parts]
    C = np.array([[character(beta,nu) for nu in parts] for beta in betas],
                 dtype=object)
    z = [prod(m**v*factorial(v) for m,v in Counter(nu).items()) for nu in parts]
    assert np.array_equal(C.T @ C, np.diag(z))
    b = (C @ pleth.reshape(p,-1)).reshape(p,U+1,H+1)
    assert not (b % scale).any()
    b //= scale

    # Independent controls: the full diagonal hook product, and P_mu(q,q)=s_mu.
    hook = np.zeros((U+1,H+1), dtype=object)
    hook[0,0] = 1
    for y,row in enumerate(mu):
        for x in range(row):
            a, l = row-1-x, 1+sum(v>x for v in mu[y+1:])
            hook[a:,l:] -= hook[:U+1-a,:H+1-l].copy()
    assert np.array_equal(b[parts.index(mu)],hook)
    at_equal = np.zeros((p,U+H+1), dtype=object)
    for i in range(U+1):
        at_equal[:,i:i+H+1] += b[:,i,:]
    assert not np.delete(at_equal,parts.index(mu),axis=0).any()
    return b

@cache
def integer_signs(coeff):
    # Integer monomial coefficients in m=k-K, low degree first.
    P = sp.Poly.from_list(list(reversed(coeff)), X, domain=sp.ZZ)
    intervals = P.intervals(inf=0, eps=sp.Rational(1,4)) if P.degree()>0 else []
    probes = {0,1}
    for (a,b),mult in intervals:
        probes.update(range(max(0,floor(a)-1),ceil(b)+2))
    # Includes the first integer in every nonempty integer sign interval,
    # and every integer root, including a possible endpoint m=0.
    values = [(m,int(P.eval(m))) for m in sorted(probes)]
    return (next((m for m,v in values if v<0), None),
            any(v==0 for m,v in values),
            len(intervals))

def test(mu):
    n = sum(mu)
    U = sum(comb(a,2) for a in mu)
    L = sum(i*a for i,a in enumerate(mu))
    K, H = U+1, L+n
    parts = list(partitions(n,n))
    b = signed_layers(mu,parts,U,L)
    bands = [j for j in range(H+1) if b[:,:,j].any()]
    cases = [(j,r) for j in bands for r in range(U+1)]
    ih = [(i,h) for i in range(U+1) for h in range(H+1)]
    flat = b.reshape(len(parts),-1)
    values = []
    for k in range(K,K+n+1):
        limit = H*k+U
        binoms = [comb(n-1+a,n-1) for a in range(limit+1)]
        W = np.array([[binoms[a] if (a := (j-h)*k+r-i)>=0 else 0
                       for j,r in cases] for i,h in ih], dtype=object)
        values.append(flat @ W)
    v = np.stack(values)
    diff = []
    for a in range(n):
        diff.append(v[0])
        v = v[1:]-v[:-1]
    assert not v.any()  # extra evaluation beyond those needed for interpolation
    D = np.stack(diff,axis=-1)
    falling = [sp.Poly(prod(X-v for v in range(a)), X) for a in range(n)]
    B = np.array([[factorial(n-1)//factorial(a)*int(falling[a].nth(w))
                   for w in range(n)] for a in range(n)], dtype=object)
    polys = D @ B  # (n-1)! times the band polynomial at k=K+X
    stats = Counter()
    witness = None
    for a,lam in enumerate(parts):
        for c,(j,r) in enumerate(cases):
            coeff = list(map(int,polys[a,c]))
            while coeff and coeff[-1]==0:
                coeff.pop()
            if not coeff:
                stats["identically_zero"] += 1
                continue
            m, has_zero, roots = integer_signs(tuple(coeff))
            stats["nonzero_with_negative" if m is not None else
                  "nonzero_with_integer_zero" if has_zero else "strictly_positive"] += 1
            stats["nonzero_with_all_Newton_differences_nonnegative"] += int(min(D[a,c])>=0)
            stats["nonzero_with_isolated_nonnegative_real_root"] += int(roots>0)
            if m is not None and (witness is None or K+m < witness[0]):
                k = K+m
                d = j*k+r
                terms = [(i,h,int(b[a,i,h])) for i,h in ih if b[a,i,h] and i+h*k<=d]
                val = sum(w*comb(n-1+d-i-h*k,n-1) for i,h,w in terms)
                assert val<0 and factorial(n-1)*val == sum(w*m**i for i,w in enumerate(coeff))
                witness = (k,lam,j,r,d,val,terms)
    print("mu",mu,"n,U,L,K", (n,U,L,K), "bands",bands,
          "Schur shapes",len(parts),"band polynomials",len(parts)*len(cases))
    print("signed layer entries (positive,negative)",
          (int((b>0).sum()),int((b<0).sum())), "classification",dict(stats))
    lam = (3,2,2,1) if n==8 else (3,3,2,1)
    j,r = H//2,U//2
    print("sample lambda,j,r",lam,j,r,"Newton differences at K",
          list(map(int,D[parts.index(lam),cases.index((j,r))])))
    print("negative witness (k,lambda,j,r,d,value,eligible nonzero i,h,b)",witness,
          flush=True)

for mu in [(3,3,2),(4,3,2)]:
    test(mu)
```
