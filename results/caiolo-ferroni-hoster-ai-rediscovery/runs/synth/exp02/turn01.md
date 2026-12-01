```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix

S = tuple(sum(1 << (i-1) for i in s) for s in
          [(1,5), (1,2,4), (1,2,4,5,6), (2,3,6,7)])
dims = (2,3,5,4)
grid = list(product(*(range(d) for d in dims)))
stride = (60,20,4,1)
types = [[] for _ in range(8)]
for u in range(128):
    rem = [s & ~u for s in S]
    options = [range(s.bit_count()) if s else [-1] for s in rem]
    for c in product(*options):
        # A matching must still exist after deleting any one row outside u.
        active = [j for j in range(4) if c[j] > 0]
        good = True
        for mask in range(1, 1 << len(active)):
            rows = nc = 0
            for i,j in enumerate(active):
                if mask >> i & 1:
                    rows |= rem[j]
                    nc += c[j]
            if nc >= rows.bit_count():
                good = False
                break
        if good:
            r = u.bit_count() + sum(max(v,0) for v in c)
            types[r].append((u,c))
assert len(types[0]) == len(types[7]) == 1
print("flat orbit types by rank:", list(map(len,types)), flush=True)

edges = {}
for r in range(2,8):
    for s in range(1,r):
        ids, ptr, const, key = [], [0], [], []
        for u,c in types[r]:
            for i,(v,e) in enumerate(types[s]):
                if v & ~u or any(y > x for x,y in zip(c,e) if x >= 0):
                    continue
                w = 1
                ix = 0
                for j,(x,y) in enumerate(zip(c,e)):
                    if y < 0:
                        assert x < 0
                    elif x < 0:
                        ix += stride[j]*y
                    else:
                        w *= comb(x,y)
                ids.append(i)
                const.append(w)
                key.append(ix)
            ptr.append(len(ids))
        edges[r,s] = (np.array(ids,np.int32), np.array(ptr,np.int32),
                      np.array(const,np.int64), np.array(key,np.int32))
weights = np.zeros((64,4),dtype=np.int64)
for stable in range(32):
    if stable & (stable << 1):
        continue
    t = 63 ^ stable
    for z in range(64):
        if z & ~t == 0:
            weights[z,stable.bit_count()] += (-1)**((t^z).bit_count())

def count(n):
    choose = np.array([prod(comb(x,y) for x,y in zip(n,p)) for p in grid],np.int64)
    flags = {}
    for r in range(1,8):
        f = np.ones((len(types[r]),1 << (r-1)),dtype=np.int64)
        for s in range(1,r):
            ids,ptr,w,key = edges[r,s]
            inc = csr_matrix((w*choose[key],ids,ptr),shape=(len(types[r]),len(types[s])))
            f[:,1<<(s-1):1<<s] = inc @ flags[s]
        flags[r] = f
    return tuple(map(int, flags[7][0] @ weights))

vals = np.array([count(n) for n in grid],np.int64).reshape(*dims,4)
assert tuple(vals[0,0,0,0]) == (1,114,720,272)
C = vals.copy()
for j,d in enumerate(dims):
    a = np.moveaxis(C,j,0).copy()
    out = np.moveaxis(C,j,0)
    for i in range(d):
        out[i] = a[0]
        a = np.diff(a,axis=0)
terms = [(p,tuple(map(int,C[p]))) for p in grid if np.any(C[p])]
def gamma(n):
    out = [0]*4
    for p,g in terms:
        w = prod(comb(x,y) for x,y in zip(n,p))
        for j in range(4):
            out[j] += w*g[j]
    return tuple(out)
def disc(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
def hp(g):
    return tuple(sum(g[j]*comb(6-2*j,i-j) for j in range(4) if 0<=i-j<=6-2*j)
                 for i in range(7))
print("nonzero binomial-basis vectors:",len(terms),
      "coordinate minima:",tuple(min(g[i] for p,g in terms) for i in range(4)))
for n in [(3,1,4,1),(6,2,8,1),(6,2,8,2),(15,5,2,1),(15,5,31,5)]:
    g = gamma(n)
    assert count(n) == g
    print(n,"gamma",g,"disc",disc(g),"H*",hp(g),flush=True)

# Look for a single pair of rational separators valid coefficientwise
# in all four independent group sizes.
qs = sorted({Fraction(i,j) for i in range(1,17) for j in range(1,65)})
def signed(g,q):
    p,d=q.numerator,q.denominator
    return g[0]*d**3-g[1]*p*d**2+g[2]*p*p*d-g[3]*p**3
pairs = []
for q in qs:
    vv = [signed(g,q) for p,g in terms]
    if max(vv) <= 0 and signed(terms[0][1],q) < 0:
        pairs.append(q)
cert = None
for q in sorted(pairs,key=lambda q:(q.denominator+q.numerator,q)):
    for t in sorted((t for t in qs if t>q),key=lambda t:(t.denominator+t.numerator,t)):
        vv = [signed(g,t) for p,g in terms]
        if min(vv)>=0 and signed(terms[0][1],t)>0:
            cert = (q,t)
            break
    if cert:
        break
print("common separators (arguments are negated):",cert)
if cert:
    for q in cert:
        v = [signed(g,q) for p,g in terms]
        print(q,"scaled coefficient min/max:",min(v),max(v),"constant:",v[0])
else:
    print("basis for further exact sign tests:",terms)
```

