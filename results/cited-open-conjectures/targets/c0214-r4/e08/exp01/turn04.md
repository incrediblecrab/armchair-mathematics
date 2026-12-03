```python
from collections import defaultdict, Counter
from fractions import Fraction
from math import comb, factorial
import numpy as np

def parts(mask, w):
    return tuple(i for i in range(w, 0, -1) if mask & (1 << (i-1)))

def connected(lam, mu):
    last = None
    for i, a in enumerate(lam):
        b = mu[i] if i < len(mu) else 0
        if a == b:
            continue
        lo, hi = i+b, i+a-1
        if last is not None:
            r, l, h = last
            if r+1 != i or max(lo,l) > min(hi,h):
                return False
        last = i, lo, hi
    return True

def exhaust(w):
    # For lambda=(w,nu) with mu_1<w, let Z be inclusion on strict
    # partitions of width <=w-1, and D[gamma,eta]=1[tail(gamma)=eta].
    # The number with tip entry u+1 is (Z^u D Z^(t-u))[mu,nu]:
    # crossing to (w,eta) imposes just tail(gamma) <= eta.
    # At t=0 the k-th Newton coefficient in u is (T-I)^k D,
    # where T(A)=Z A Z^(-1).
    ps = [parts(i,w-1) for i in range(1 << (w-1))]
    m = len(ps)
    index = {p:i for i,p in enumerate(ps)}
    cells = [(r,c) for r in range(w-1) for c in range(r,w-1)]
    cellbits = {p:1 << i for i,p in enumerate(cells)}
    masks = [sum(cellbits[r,c] for r,a in enumerate(p) for c in range(r,r+a))
             for p in ps]
    ix = {v:i for i,v in enumerate(masks)}
    edges = []
    for c in reversed(range(len(cells))):
        bit = 1 << c
        links = [(ix[b-bit],j) for j,b in enumerate(masks) if b&bit and b-bit in ix]
        if links:
            lo,hi = zip(*links)
            edges.append((np.array(lo), np.array(hi)))
    alpha = np.zeros((m,m),dtype=object)
    tails = [index[p[1:]] for p in ps]
    alpha[np.arange(m),tails] = 1
    groups = defaultdict(list)
    for i,mu in enumerate(ps):
        tail = masks[tails[i]]
        for j,nu in enumerate(ps):
            if masks[j] & tail == tail:
                groups[w+sum(nu)-sum(mu)].append((i,j))
    # Encode H(y/(1+y))*(1+y)^(n-1) as signed base-R digits.
    # Its coefficients are bounded by n!*4^n: at most n!*2^(n-1)
    # strict chains, each contributing at most 2^(n-1) per coefficient.
    data = {}
    for n,pairs in groups.items():
        i,j = zip(*pairs)
        bits = (factorial(n)*4**n).bit_length()+1
        data[n] = (np.array(i),np.array(j),bits,np.zeros(len(i),dtype=object))
    for k in range(max(groups)):
        for n,(i,j,bits,digits) in data.items():
            if k < n:
                digits *= (1 << bits)+1
                if k%2:
                    digits -= alpha[i,j]
                else:
                    digits += alpha[i,j]
        z = alpha.copy()
        for lo,hi in edges:
            z[lo,:] += z[hi,:]
            z[:,hi] -= z[:,lo]
        alpha = z-alpha
    assert not alpha.any()
    stats = Counter()
    bad = []
    for n,(rows,cols,bits,digits) in data.items():
        R = 1 << bits
        for i,j,z in zip(rows,cols,digits):
            B = []
            for _ in range(n):
                b = z & (R-1)
                if b >= R//2:
                    b -= R
                B.append(b)
                z = (z-b) >> bits
            assert z == 0
            lam,mu = (w,)+ps[j],ps[i]
            if not connected(lam,mu):
                assert not any(B), (lam,mu,B)
                stats["disconnected_zero"] += 1
                continue
            assert any(B), (lam,mu)
            if min(B)<0:
                stats["mixed_or_negative"] += 1
                if len(bad)<4:
                    bad.append((lam,mu,B))
            else:
                stats["connected_nonnegative_density"] += 1
            if mu == (2,) and lam in [(4,3,1),(5,4,2,1)]:
                ref = [0,0,2,2,0,0] if w==4 else [0,0,0,2,12,14,4,0,0,0]
                assert B == ref
            if not mu and lam == tuple(range(w,0,-1)):
                assert sum(Fraction(b,n*comb(n-1,l)) for l,b in enumerate(B)) == Fraction(2**w,w*comb(2*w,w))
    print("width",w,"tip present:",dict(stats), "first mixed cases:",bad,flush=True)
    return stats

total = Counter()
for w in range(1,11):
    total.update(exhaust(w))
print("total",dict(total))
```
