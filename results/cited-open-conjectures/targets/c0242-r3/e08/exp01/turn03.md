```python
from math import comb
from itertools import product
from sympy import isprime, primerange
import numpy as np

n = 8276
p0 = 2069
assert isprime(p0) and n == 4*p0
layers = [s+i for s in (0,4129,8258) for i in range(19)]
masks = (0x3ffff80000, 0, 0x155557ffffaaaaa, 0x15555400002aaaa)
for tag,m in enumerate(masks):
    b = {k:(m>>j)&1 for j,k in enumerate(layers)}
    # Lucas: M_0 mod 2069 uses only the five multiples of 2069.
    opts = [(x,y) for x,y in product(range(2),repeat=2)
            if (b[0]-4*x+6*b[2*p0]-4*y+b[n])%p0 == 0]
    print("mask index, (F(2069),F(6207)):", tag, opts, flush=True)
    assert bool(opts) == (m == 0)

def blocks(s):
    out = []
    for k in sorted(s):
        if out and k == out[-1][1]+1:
            out[-1] = (out[-1][0],k)
        else:
            out.append((k,k))
    return out

Z = set(range(68)) | set(range(4127,4150)) | set(range(8209,n+1)) | {2069,6207}
P = set(primerange(3299,4134)) | set(primerange(6599,8274))
P = {int(p) for p in P}
def bands(p):
    a,r = divmod(n-3,p)
    return [(j*p,j*p+r+3) for j in range(a+1)]

# Choose a prime by counting the unknown layers on its four rows.
# Recompute the ordering only when Z grows.
rep = sum(1<<(16*j) for j in range(4))
hi = np.uint64(32768*rep)
def subs(v,p):
    z = np.zeros(1<<len(v),dtype=np.uint64)
    bias = np.uint64((32768-p)*rep)
    for i,c in enumerate(v):
        h = 1<<i
        s = z[:h]+np.uint64(c)
        z[h:2*h] = s - (((s+bias)&hi)>>np.uint64(15))*np.uint64(p)
    return z

def solve(p,ks):
    a,r = divmod(n-3,p)
    c = [1]
    for i in range(1,r+1):
        c.append(-c[-1]*(r-i+1)*pow(i,-1,p)%p)
    cols = []
    for k in ks:
        j,i = divmod(k,p)
        f = (-1)**j*comb(a,j)
        cols.append(tuple(f*c[i-t]%p if 0<=i-t<=r else 0 for t in range(4)))
    def pack(v):
        return sum(x<<(16*i) for i,x in enumerate(v))
    h = len(ks)//2
    L = subs([pack(v) for v in cols[:h]],p)
    perm = np.argsort(L)
    L = L[perm]
    R = subs([pack(tuple(-x%p for x in v)) for v in cols[h:]],p)
    total = used = 0
    for start in range(0,len(R),1<<17):
        rr = R[start:start+(1<<17)]
        lo = L.searchsorted(rr)
        ok = np.nonzero((lo<len(L)) & (L[np.minimum(lo,len(L)-1)]==rr))[0]
        if len(ok):
            end = L.searchsorted(rr[ok],side='right')
            for j,e in zip(ok,end):
                left = perm[lo[j]:e]
                total += len(left)
                used |= int(np.bitwise_or.reduce(left)) | ((start+int(j))<<h)
    assert total >= 1
    return total, {k for i,k in enumerate(ks) if not (used>>i)&1}

steps = []
while P:
    prefix = np.zeros(n+2,dtype=np.int32)
    prefix[1:] = 1
    prefix[np.fromiter((k+1 for k in Z),dtype=np.int32)] = 0
    np.cumsum(prefix,out=prefix)
    choices = sorted((sum(int(prefix[v+1]-prefix[u]) for u,v in bands(p)),-p) for p in P)
    count,np_ = choices[0]
    p = -np_
    if count>42:
        print("frontier:",[(u,-v) for u,v in choices[:12]])
        break
    P.remove(p)
    if count == 0:
        continue
    ks = [k for u,v in bands(p) for k in range(u,v+1) if k not in Z]
    assert len(ks)==count and len(set(ks))==count
    total,new = solve(p,ks)
    steps.append((p,count,total,len(new)))
    Z.update(new)
    if total!=1 or count>=36:
        print("p, free, lifts, forced zeros:",steps[-1],flush=True)

print("productive steps:",steps)
print("zero blocks:",blocks(Z))
```
