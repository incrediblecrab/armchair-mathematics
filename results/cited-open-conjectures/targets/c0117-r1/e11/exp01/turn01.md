```python
import math
import hashlib
import numpy as np
from sympy import prevprime

hs = range(16, 22)
N = max(h*h + 3*h for h in hs) + 1
K = max(4*h + 10 for h in hs) - 1
L = N + K
ns = [4, 8] + list(range(min(h*h+h for h in hs)-1, N+1))
take = np.array(ns, dtype=np.int64)
idx = np.arange(1, L+1, dtype=np.int64)
bound = math.factorial(N)

# All convolutions below have at most L+1 summands in [0,p^2).
assert (L+1)*100_000_000**2 < 2**63

def inverse_series(a, n, p):
    assert a[0] == 1
    g = np.ones(1, dtype=np.int64)
    while len(g) < n:
        m = len(g)
        t = min(2*m, n)
        err = np.convolve(a[:t], g)[m:t] % p
        corr = -np.convolve(g, err)[:t-m] % p
        g = np.concatenate((g, corr))
    return g

def width_residues(p):
    fac = [1]
    for j in range(1, L+1):
        fac.append(fac[-1]*j % p)
    fi = np.empty(L+1, dtype=np.int64)
    u = pow(fac[-1], -1, p)
    for j in range(L, -1, -1):
        fi[j] = u
        u = u*j % p
    scale = np.array([fac[j]**2 % p for j in ns], dtype=np.int64)
    a = fi*fi % p  # T_1
    prev = None
    out = np.empty((len(ns), K), dtype=np.int64)
    out[:, 0] = 1  # exactly one decreasing permutation at every sampled size
    assert np.all(a[take]*scale % p == 1)
    for k in range(1, K):
        q = len(a)-1
        da = a[1:]*idx[:q] % p
        rhs = np.convolve(a[:q], da*idx[:q] % p)[:q] % p
        rhs[1:] -= np.convolve(da[:-1], da[:-1])[:q-1] % p
        rhs %= p
        if prev is None:
            nxt = rhs
        else:
            nxt = np.convolve(rhs, inverse_series(prev, q, p))[:q] % p
        assert nxt[0] == 1
        out[:, k] = (nxt[take]-a[take])*scale % p
        prev, a = a, nxt
    return out

M, p, primes, counts = 1, 100_000_000, 0, None
while M <= bound:
    p = int(prevprime(p))
    assert p > L
    r = width_residues(p).astype(object)
    if counts is None:
        counts = r
    else:
        counts += M * (((r-counts) % p) * pow(M, -1, p) % p)
    M *= p
    primes += 1

rows = {j: [0] + row.tolist() for j, row in zip(ns, counts)}
assert rows[4][1:5] == [1, 13, 9, 1]
assert rows[8][1:9] == [1, 1429, 14337, 17557, 6105, 841, 49, 1]
for j, row in rows.items():
    assert row[1] == 1 and row[2]+1 == math.comb(2*j, j)//(j+1)
    assert sum(row) <= math.factorial(j)
    if j <= K:
        assert sum(row) == math.factorial(j)
print("N,K,L,primes,CRT bits,N! bits:", N,K,L,primes,M.bit_length(),bound.bit_length())

def coeff(left, right, d):
    return sum(left[k]*right[d-k] for k in range(1,d))

# R = s Z(s,s,d)/((s+1) Z(s-1,s+1,d)) = C/B for the raw coefficients.
scale = 10**15
digest = hashlib.sha256()
overall = None
signs = [0,0,0]
witness = None
for h in hs:
    best = None
    worst = None
    local = [0,0,0]
    for a in range(-h, h+1):
        s = h*h+2*h+a
        for b in range(-10,11):
            d = 4*h+b
            C = coeff(rows[s],rows[s],d)
            B = coeff(rows[s-1],rows[s+1],d)
            assert B > 0
            D = B-C
            local[(D>0)-(D<0)+1] += 1
            digest.update((str(D)+"\n").encode("ascii"))
            rec = (C,B,h,a,b,s,d)
            if best is None or C*best[1] > best[0]*B:
                best = rec
            if worst is None or C*worst[1] < worst[0]*B:
                worst = rec
            if D < 0 and witness is None:
                witness = (s,s,d,D)
    signs = [i+j for i,j in zip(signs,local)]
    C,B,_,a,b,s,d = best
    print("h,signs(-,0,+),peak(a,b,s,d),floor(1e15*peak),floor(1e15*min):",
          h,local,(a,b,s,d),scale*C//B,scale*worst[0]//worst[1])
    if overall is None or C*overall[1] > overall[0]*B:
        overall = best

C,B,h,a,b,s,d = overall
print("total signs:",signs,"global peak (h,a,b,s,d):",(h,a,b,s,d))
print("global exact bracket: floor(1e30*R) =",10**30*C//B)
print("SHA256 of signed decimal D followed by LF in increasing (h,a,b):",digest.hexdigest())
if witness is not None:
    print("certified (m,n,d,D):",witness)
```
