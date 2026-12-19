```python
from math import comb
from collections import defaultdict
import numpy as np

n, m = 8281, 8278
p, nextp = 6917, 6911
fold = list(range(1335, 1365))
extra = list(range(1365, 1371))

def columns(s):
    a, r = divmod(m, s)
    low = [1]
    for i in range(1, r+1):
        low.append(-low[-1]*(r+1-i)*pow(i, -1, s) % s)
    def coeff(i):
        j, v = divmod(i, s)
        return (-1)**j*comb(a,j)*low[v] % s if 0 <= j <= a and v <= r else 0
    return {k:tuple(coeff(k-u) for u in range(4))
            for j in range(a+1) for k in range(s*j, s*j+r+4)}

C, D = columns(p), columns(nextp)
known = set(range(1335)) | set(range(3491,4791)) | set(range(6947,n+1))
assert C.keys()-known == set(fold) | {n-k for k in fold}
assert D.keys()-(known | C.keys()) == set(extra) | {n-k for k in extra}
assert all(C[n-k] == C[k][::-1] for k in fold)
assert all(D[n-k] == D[k][::-1] for k in fold+extra)

def sums4(ids, cols, s):
    v = [(0,0,0,0)]
    for k in ids:
        c = cols[k]
        v += [tuple((a+b)%s for a,b in zip(w,c)) for w in v]
    return v

extensions = defaultdict(list)
for i,v in enumerate(sums4(extra+[n-k for k in extra], D, nextp)):
    extensions[v].append(i)

rep = 0x0001000100010001
def pack(v):
    return sum(int(z) << (16*i) for i,z in enumerate(v))
def add(x,y,s):
    z = x+y
    flags = ((z+np.uint64((32768-s)*rep)) & np.uint64(32768*rep)) >> np.uint64(15)
    return z-flags*np.uint64(s)
def subs(keys,s):
    out = np.empty(1<<len(keys),np.uint64)
    out[0] = 0
    for i,c in enumerate(keys):
        d = 1<<i
        out[d:2*d] = add(out[:d],np.uint64(c),s)
    return out

# For two independently labeled subsets with folded sums v,w, the condition
# is v = -reverse(w). Two difference coordinates agree and two sums negate.
def transform(v):
    a,b,c,d = v
    return pack(((a-d)%p,(b-c)%p,(a+d)%p,(b+c)%p))
keys = [transform(C[k]) for k in fold]
A, B = subs(keys[:15],p), subs(keys[15:],p)
ac = (A & 65535).astype(np.int32)
bc = (B & 65535).astype(np.int32)
ix = np.argsort(bc,kind="stable").astype(np.int32)
starts = np.searchsorted(bc[ix],np.arange(p+1)).astype(np.int32)
ar = np.arange(len(A),dtype=np.int32)
B = B[ix]

matched = extended = seen = 0
def record(left,right):
    global matched,extended
    st = [k for j,k in enumerate(fold) if left>>j & 1]
    st += [n-k for j,k in enumerate(fold) if right>>j & 1]
    assert all(sum(C[k][u] for k in st)%p==0 for u in range(4))
    matched += 1
    target = tuple(-sum(D[k][u] for k in st)%nextp for u in range(4))
    for mask in extensions.get(target,()):
        new = extra+[n-k for k in extra]
        full = st+[k for j,k in enumerate(new) if mask>>j & 1]
        assert all(sum(D[k][u] for k in full)%nextp==0 for u in range(4))
        extended += 1
        print("6911 extension:",sorted(full),flush=True)

for bucket in range(p):
    v = (bucket-ac)%p
    begin = starts[v]
    counts = starts[v+1]-begin
    ends = counts.cumsum(dtype=np.int32)
    ai = np.repeat(ar,counts)
    bi = np.arange(len(ai),dtype=np.int32)+(begin+counts-ends)[ai]
    z = add(A[ai],B[bi],p)
    seen += len(z)
    d = (z>>16) & 65535
    e = (z>>32) & 65535
    f = z>>48
    flip = (e>p//2) | ((e==0) & (f>p//2))
    fixed = (e==0) & (f==0)
    key = d | (np.minimum(e,np.uint64(p)-e)<<16) | (
        np.where(flip & (f!=0),np.uint64(p)-f,f)<<32)
    def label(i):
        return int(ai[i]) | (int(ix[bi[i]])<<15)
    for i in np.flatnonzero(fixed):
        record(label(i),label(i))
    ordered = np.sort(key)
    for h in np.unique(ordered[1:][ordered[1:]==ordered[:-1]]):
        ids = np.flatnonzero(key==h)
        for i in ids:
            for j in ids:
                if i!=j and (flip[i]!=flip[j] or (fixed[i] and fixed[j])):
                    record(label(i),label(j))
    if (bucket+1)%500==0:
        print("completed buckets",bucket+1,"side labels",seen,
              "6917 matches",matched,"6911 extensions",extended,flush=True)
assert seen == 1<<30
print("complete: 6917 ordered labeled matches =",matched,
      "; 6911 labeled extensions =",extended,"; side labels =",seen,flush=True)
```
