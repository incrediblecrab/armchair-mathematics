```python
from math import comb
import numpy as np

p = 998244353
points = (3, 243)
# Equal-half singleton switches: C,E have order a, U,V have order b.
# No auxiliary hubs: the three new edges are U-C, C-E, E-V.
# K(C,U) is symmetric in C,U, so transposed minors cover a<b too.
H = range(14, 19)
N = max(H) - 3

kids = [()]
lo, hi = {1: 0}, {1: 1}
blocks = {}
for n in range(2, N + 1):
    lo[n] = len(kids)
    blocks[n] = []
    for s in range(1, n):
        tail, limb = [], []
        for t in range(lo[n-s], hi[n-s]):
            lower = max(lo[s], kids[t][-1] if kids[t] else 0)
            for u in range(lower, hi[s]):
                kids.append(kids[t] + (u,))
                tail.append(t - lo[n-s])
                limb.append(u - lo[s])
        if tail:
            blocks[n].append((s, np.array(tail), np.array(limb)))
    hi[n] = len(kids)
counts = [hi[n] - lo[n] for n in range(1, N+1)]
assert counts == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811]

def mm(A, B):
    # Every signed int64 dot-product chunk is below 8*p^2.
    v = np.zeros((A.shape[0], B.shape[1]), dtype=np.int64)
    for k in range(0, A.shape[1], 8):
        v = (v + (A[:, k:k+8] @ B[k:k+8]) % p) % p
    return v

def data(q):
    w = np.array([0] + [pow(1-pow(q,j,p), -1, p) for j in range(1, 2*max(H)+1)],
                 dtype=np.int64)
    B = {1: np.array([[0,1]], dtype=np.int64)}
    S = {1: w[1:2]}
    for n in range(2, N+1):
        parts = []
        for s, t, u in blocks[n]:
            left = B[n-s][t]
            factor = (-B[s][u]) % p
            factor[:,0] = S[s][u]
            v = np.zeros((len(t), n+1), dtype=np.int64)
            for j in range(s+1):
                v[:,j:j+n-s+1] += left * factor[:,j,None]
            # At any coefficient at most min(s+1,n-s+1) <= 8 products.
            parts.append(v % p)
        B[n] = np.concatenate(parts)
        S[n] = mm(B[n], w[:n+1,None]).ravel()
    return w, B, S

data_at = [data(q) for q in points]

def K(a, b, d):
    w, B, S = d
    ij = np.arange(1,b+1)[:,None] + np.arange(1,a+1)
    return (S[b][:,None]*S[a] - mm(mm(B[b][:,1:], w[ij]), B[a][:,1:].T)) % p

def cert_pairs(x, y, inv_y):
    bad = np.flatnonzero((x == 0) & (y == 0))
    for k0 in bad:
        k = int(k0)
        for l in range(len(x)):
            if l != k and (l > k or x[l] or y[l]):
                yield k,l
    key = x * inv_y % p
    key[y == 0] = p
    key[bad] = p+1
    idx = np.argsort(key)
    vals = key[idx]
    for v0 in np.flatnonzero((vals[:-1] == vals[1:]) & (vals[:-1] != p+1)):
        v = int(v0)
        k = int(idx[v])
        j = v+1
        while j < len(x) and vals[j] == vals[v]:
            yield k,int(idx[j])
            j += 1

def code(t):
    return '(' + ''.join(code(x) for x in kids[t]) + ')'

print("n  (a,b): #minors, q3-ties, both-ties, product_squared_det243_on_q3_ties", flush=True)
for h in H:
    totals = [0,0,0]
    delta = 1
    examples = []
    for b in range(3, h//2+1):
        a = h-b
        M, R = [K(a,b,d) for d in data_at]
        if a == b:
            assert np.array_equal(M, M.T) and np.array_equal(R, R.T)
        invM = np.fromiter((pow(int(x),-1,p) if x else 0 for x in M.flat),
                           dtype=np.int64, count=M.size).reshape(M.shape)
        nb,na = M.shape
        nt, both, prod = 0,0,1
        for j in range(1, nb):
            for i in range(j):
                for k,l in cert_pairs(M[i], M[j], invM[j]):
                    assert (int(M[i,k])*int(M[j,l])-int(M[i,l])*int(M[j,k])) % p == 0
                    d = (int(R[i,k])*int(R[j,l])-int(R[i,l])*int(R[j,k])) % p
                    nt += 1
                    prod = prod*d*d % p
                    if d == 0:
                        both += 1
                        if len(examples) < 6:
                            examples.append(tuple(map(code,(lo[a]+k,lo[a]+l,lo[b]+i,lo[b]+j))))
        count = comb(na,2)*comb(nb,2)
        print(2*h,(a,b),count,nt,both,prod, flush=True)
        for j,v in enumerate((count,nt,both)):
            totals[j] += v
        delta = delta*prod % p
    print("order total (a>=b)",2*h,totals,"delta",delta,"survivors (C,E,U,V)",examples,flush=True)
```
