```python
from math import comb
from time import monotonic
import numpy as np

n, m = 8280, 8277
start = monotonic()
live = set(range(288, 4001)) | set(range(4280, 7993))
rep = 0x0001000100010001
high = np.uint64(rep << 15)

def column(p, k):
    return tuple(((-1 if (k-t) & 1 else 1) * comb(m, k-t)) % p
                 if 0 <= k-t <= m else 0 for t in range(4))

def active(p):
    a, r = divmod(m, p)
    return sorted(live & {i*p+j for i in range(a+1) for j in range(r+4)})

def pack(w, sign, p):
    return np.uint64(sum(((sign*x) % p) << (16*t) for t, x in enumerate(w)))

def add(x, y, p):
    z = x + y
    return z - (((z + np.uint64((32768-p)*rep)) & high) >> np.uint64(15))*np.uint64(p)

def sums(ks, sign, p, cols):
    a = np.zeros(1, dtype=np.uint64)
    for k in ks:
        a = np.concatenate((a, add(a, pack(cols[k], sign, p), p)))
    return a

def decode(i, ks):
    return {k for j, k in enumerate(ks) if (i >> j) & 1}

# Split each labeled half into two quarters. Bucket by the fourth
# residue only for memory management; matches must agree in all four.
def quarters(ks, sign, p, cols):
    h = len(ks)//2
    low = sums(ks[:h], sign, p, cols)
    upper = sums(ks[h:], sign, p, cols)
    top = (low >> np.uint64(48)).astype(np.int32)
    order = np.argsort(top)
    low = low[order]
    top = top[order]
    lookup = np.searchsorted(np.concatenate((top, top+p)), np.arange(2*p+1))
    top_u = (upper >> np.uint64(48)).astype(np.int32)
    low = np.tile(low, 2)
    order = np.tile(order.astype(np.uint32), 2)
    def bucket(b, e):
        x = (b-top_u) % p
        lo, hi = lookup[x], lookup[x+e-b]
        cnt = hi-lo
        ends = np.cumsum(cnt)
        u = np.repeat(np.arange(len(upper), dtype=np.int32), cnt)
        v = (lo-ends+cnt)[u] + np.arange(int(ends[-1]), dtype=np.int32)
        keys = add(low[v], upper[u], p)
        ids = order[v] | (u.astype(np.uint32) << h)
        return keys, ids
    return bucket

p = 3989
S = active(p)
L, R = [k for k in S if 2*k<n], [k for k in S if 2*k>=n]
assert len(L) == len(R) == 27
cols = {k:column(p,k) for k in S}
left, right = quarters(L, 1, p, cols), quarters(R, -1, p, cols)
opts = []
sizes = [0,0]
for b in range(0,p,16):
    e = min(b+16,p)
    A, ai = left(b,e)
    B, bi = right(b,e)
    sizes[0] += len(A)
    sizes[1] += len(B)
    ia, ib = np.argsort(A), np.argsort(B)
    X, Y = A[ia], B[ib]
    pos = np.searchsorted(X,Y)
    hit = np.flatnonzero(X[np.minimum(pos,len(X)-1)] == Y)
    ends = np.searchsorted(X,Y[hit],side="right")
    for j,end in zip(hit,ends):
        y = decode(int(bi[ib[j]]),R)
        for i in ia[pos[j]:end]:
            opts.append(frozenset(decode(int(ai[i]),L) | y))
assert sizes == [1<<27]*2 and len(opts) == len(set(opts))
assert all(all(sum(cols[k][t] for k in o)%p == 0 for t in range(4)) for o in opts)
print("3989: half sizes, matches, reflection-invariant matches, seconds:",
      sizes,len(opts),sum(o == {n-k for k in o} for o in opts),
      round(monotonic()-start,2),flush=True)

p = 7963
S2 = active(p)
cols2 = {k:column(p,k) for k in S2}
free = sorted(set(S2)-set(S))
L2, R2 = [k for k in free if 2*k<n], [k for k in free if 2*k>=n]
assert len(L2) == len(R2) == 15
A = sums(L2,1,p,cols2)
order = np.argsort(A)
X = A[order]
B = sums(R2,-1,p,cols2)
extended = []
hist = {}
for o in opts:
    fixed = o & cols2.keys()
    w = tuple(sum(cols2[k][t] for k in fixed) for t in range(4))
    Y = add(B,pack(w,-1,p),p)
    pos = np.searchsorted(X,Y)
    hit = np.flatnonzero(X[np.minimum(pos,len(X)-1)] == Y)
    old = len(extended)
    for j,end in zip(hit,np.searchsorted(X,Y[hit],side="right")):
        y = o | decode(int(j),R2)
        for i in order[pos[j]:end]:
            extended.append(frozenset(y | decode(int(i),L2)))
    c = len(extended)-old
    hist[c] = hist.get(c,0)+1
assert frozenset() in extended and len(set(extended)) == len(extended)
assert all(all(sum(cols2[k][t] for k in o if k in cols2)%p == 0
               for t in range(4)) for o in extended)
domain = sorted(set(S)|set(S2))
print("7963: free half sizes, extension multiplicity histogram, total:",
      (len(A),len(B)),sorted(hist.items()),len(extended))
print("joint domain:",domain)
print("joint options, hex masks in ascending domain order:",
      [hex(sum(1<<i for i,k in enumerate(domain) if k in o)) for o in extended])
print("seconds:",round(monotonic()-start,2))
```
