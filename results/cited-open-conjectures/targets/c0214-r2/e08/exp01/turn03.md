```python
from math import comb
from fractions import Fraction
import numpy as np

def table(b, p, q):
    n = 1 << b
    ix = np.arange(n)
    tail = [a ^ (1 << (a.bit_length()-1)) if a else 0 for a in range(n)]
    w = np.zeros((n,n), dtype=np.int64)
    s = np.zeros_like(w)
    for k in range(2*b+2):
        bound = max(abs(int(w.min())),abs(int(w.max())))
        for j in range(b):
            bound *= j+2
            assert bound < 2**63
            m = 1 << j
            v = w.reshape(n,-1,2*m)
            v[:,:,m] -= v[:,:,0]
            for r in range(j):
                h = 1 << r
                v[:,:,m:m+h] -= v[:,:,h:2*h]
        assert n*max(abs(int(w.min())),abs(int(w.max()))) < 2**63
        for j in range(b):
            m = 1 << j
            v = w.reshape(-1,2*m,n)
            v[:,0,:] += v[:,m,:]
            for r in range(j):
                h = 1 << r
                v[:,h:2*h,:] += v[:,m:m+h,:]
        w *= -1
        w[ix,tail] += comb(2*b+1,k)
        if k == 2*b+1:
            assert not w.any()
            break
        t = p**k*q**(2*b-k)
        assert t*max(abs(int(w.min())),abs(int(w.max()))) + int(abs(s).max()) < 2**63
        s += t*w
    return s

# F_h is the block with h leading 01 bit pairs, divided by (2pq/(p+q)^2)^h.
# Compare the four blocks of F_h on r+1 bits to F_{h+delta} on r bits.
# Set F_{-1}=I, an absorbing state for matched bits.
p,q,r = 2,3,3
z = p+q
tabs = {b:table(b,p,q) for b in range(r,r+6)}
def state(h,r):
    n = 1 << r
    if h == -1:
        return np.eye(n,dtype=np.int64), 1
    return tabs[r+h][:n,-n:], z**(2*r)*(2*p*q)**h

def ratio(a,ad,b,bd):
    aa,bb = list(map(int,a.flat)),list(map(int,b.flat))
    j = next((j for j,t in enumerate(bb) if t),None)
    if j is None:
        return "zero reference"
    if all(x*bb[j] == y*aa[j] for x,y in zip(aa,bb)):
        return Fraction(aa[j]*bd,bb[j]*ad)
    return "not proportional"

n = 1 << r
for h in range(5):
    a,ad = state(h,r+1)
    weights = {}
    for i,j in [(0,0),(0,1),(1,0),(1,1)]:
        b,bd = state(h+j-i,r)
        weights[str(i)+str(j)] = ratio(a[n*i:n*(i+1),n*j:n*(j+1)],ad,b,bd)
    print("height",h,"weights",weights)
    v,vd = state(h,r)
    print("  empty/empty and empty/full suffix:",Fraction(int(v[0,0]),vd),Fraction(int(v[0,-1]),vd))
```

