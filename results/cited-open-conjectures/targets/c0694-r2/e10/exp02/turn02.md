```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="s16-h13-"))
src = r'''
import itertools as it
import hashlib
import math
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix

U = np.uint64
I = U(sum(i << (4*i) for i in range(16)))
T = list(it.combinations(range(16),2))
P = np.array([1 << (4*i) for i in range(16)],dtype=U)
rot = np.array([[(i+r)%13 if i<13 else i for i in range(16)] for r in range(13)])
mask = np.arange(65536,dtype=np.int32)
lo = mask & 8191
best = np.argmin(np.stack([((lo<<r | lo>>(13-r)) & 8191) for r in range(13)]),axis=0)
wt = np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
sb = np.array([int(bool(i&15))+2*int(bool(i>>4)) for i in range(256)],dtype=np.uint16)
lut = np.empty((13,8,256),dtype=U)
for r in range(13):
    for j in range(8):
        lut[r,j] = [(int(rot[r,b&15]) << (4*int(rot[r,2*j]))) |
                    (int(rot[r,b>>4]) << (4*int(rot[r,2*j+1]))) for b in range(256)]

def octets(x):
    return np.ascontiguousarray(x,dtype=U).view(np.uint8).reshape(-1,8)

def sm(x):
    b = octets(x)
    s = np.zeros(len(b),dtype=np.uint16)
    for j in range(8):
        s |= sb[b[:,j]] << (2*j)
    return s

def conj(x,r):
    b = octets(x)
    v = np.zeros(len(b),dtype=U)
    for j in range(8):
        v |= lut[r,j,b[:,j]]
    return v

def canon(x):
    return conj(x,best[sm(x^I)])

def cycles(p):
    used = set()
    out = []
    for i in range(len(p)):
        if i not in used:
            a = []
            while i not in used:
                a.append(i)
                used.add(i)
                i = p[i]
            out.append(a)
    return out

def shell(d):
    chunks = []
    for k in range(d+1,2*d+1):
        pats = np.array([p for p in it.permutations(range(k))
                         if all(i!=j for i,j in enumerate(p)) and k-len(cycles(p))==d])
        if not len(pats):
            continue
        for m in np.flatnonzero((best==0) & (wt==k)):
            a = np.array([i for i in range(16) if (int(m)>>i)&1])
            chunks.append(I ^ ((a[pats]^a).astype(U) @ P[a]))
    return np.sort(np.concatenate(chunks))

def swap(x,i,j):
    q = ((x>>(4*i)) ^ (x>>(4*j))) & U(15)
    return x ^ (q<<(4*i)) ^ (q<<(4*j))

def find(keys,x):
    idx = np.searchsorted(keys,x)
    ok = (idx<len(keys)) & (keys[np.minimum(idx,len(keys)-1)]==x)
    return ok,idx

def build():
    R,C = shell(3),shell(4)
    assert (len(R),len(C))==(16800,376894)
    safe = np.ones(len(C),dtype=bool)
    for r in range(1,7):
        safe &= wt[sm(C^conj(C,r))]>4
    C = C[safe]
    assert len(C)==376336
    rr,cc = [],[]
    for i,j in T:
        ok,idx = find(C,canon(swap(R,i,j)))
        rr.append(np.flatnonzero(ok).astype(np.int32))
        cc.append(idx[ok].astype(np.int32))
    rr,cc = np.concatenate(rr),np.concatenate(cc)
    A = coo_matrix((np.ones(len(rr),np.uint8),(rr,cc)),shape=(len(R),len(C))).tocsr()
    assert A.nnz==len(rr)==1952328
    B = A.tocsc()
    ar = np.diff(B.indptr)
    L = np.full((len(C),int(ar.max())),len(R),dtype=np.int32)
    L[np.repeat(np.arange(len(C)),ar),np.arange(B.nnz)-np.repeat(B.indptr[:-1],ar)] = B.indices
    return R,C,A.indptr,A.indices,L

# For two centers of equal length sharing only outward neighbors:
# a 3-cycle difference is impossible, since joining three distinct
# cycles raises length by two. For a double swap, both swaps must
# connect the same two cycles, so the second swap cuts the joined cycle.
def outward(c,C):
    p = int(C[c])
    cs = [a for a in cycles([(p>>(4*i))&15 for i in range(16)]) if len(a)>1]
    words = []
    for a,b in it.combinations(cs,2):
        for i,j in it.combinations(a,2):
            for k,l in it.combinations(b,2):
                for v,w in [(k,l),(l,k)]:
                    z = p
                    for x,y in [(i,v),(j,w)]:
                        q = ((z>>(4*x))^(z>>(4*y)))&15
                        z ^= (q<<(4*x)) | (q<<(4*y))
                    words.append(z)
    if not words:
        return np.empty(0,dtype=np.int32)
    ok,idx = find(C,canon(np.array(words,dtype=U)))
    return np.unique(idx[ok]).astype(np.int32)

def verify(R,C,picks):
    chosen = C[np.asarray(picks,dtype=np.int32)]
    v = np.concatenate([canon(swap(chosen,i,j)) for i,j in T])
    assert len(np.unique(v))==len(v)
    down,idx = find(R,v)
    return int(down.sum()),int((~down).sum()),hashlib.sha256(chosen.astype("<u8").tobytes()).hexdigest()

def greedy(R,C,ptr,col,L):
    m = len(R)
    degree = np.r_[np.diff(ptr),0]
    alive = np.ones(len(C),dtype=bool)
    covered = np.zeros(m,dtype=bool)
    picks = []
    dead = None
    while True:
        rows = np.flatnonzero((~covered) & (degree[:m]>0))
        if not len(rows):
            break
        r = rows[np.argmin(degree[rows])]
        opts = col[ptr[r]:ptr[r+1]]
        opts = opts[alive[opts]]
        assert len(opts)==degree[r]
        ls = L[opts]
        w = np.where(ls<m,1.0/np.maximum(degree[ls],1),0).sum(axis=1)
        c = int(opts[np.argmax(w)])
        down = L[c,L[c]<m]
        assert not covered[down].any()
        covered[down] = True
        picks.append(c)
        killed = np.unique(np.concatenate([col[ptr[j]:ptr[j+1]] for j in down]+[outward(c,C)]))
        killed = killed[alive[killed]]
        alive[killed] = False
        aff = L[killed].ravel()
        np.subtract.at(degree,aff[aff<m],1)
        if dead is None and np.any((~covered) & (degree[:m]==0)):
            j = np.flatnonzero((~covered) & (degree[:m]==0))[0]
            dead = len(picks),int(covered.sum()),f"{int(R[j]):016x}"
    assert not alive.any()
    return np.array(picks,dtype=np.int32),dead
'''
(work/"layer.py").write_text(src)
exec(compile(src,str(work/"layer.py"),"exec"))
R,C,ptr,col,L = build()
np.savez(work/"data.npz",R=R,C=C,ptr=ptr,col=col,L=L)
print("continuation directory:",str(work),flush=True)

# Check the short conflict generator against all products of two distinct
# transpositions on a deterministic sample drawn from each inward arity.
identity = tuple(range(16))
ds = {identity}
for i,j in T:
    for k,l in T:
        a = list(identity)
        a[i],a[j] = a[j],a[i]
        a[k],a[l] = a[l],a[k]
        ds.add(tuple(a))
assert len(ds)==6581
D = np.array(sorted(ds),dtype=np.uint8)
rng = np.random.default_rng(130016)
arity = (L<len(R)).sum(axis=1)
for ar in np.unique(arity):
    for c in rng.choice(np.flatnonzero(arity==ar),20,replace=False):
        a = np.array([(int(C[c])>>(4*i))&15 for i in range(16)],dtype=U)
        ok,idx = find(C,canon(a[D]@P))
        down = L[c,L[c]<len(R)]
        fast = np.unique(np.concatenate([col[ptr[j]:ptr[j+1]] for j in down]+[outward(c,C)]))
        assert np.array_equal(fast,np.unique(idx[ok]))
print("100 exhaustive difference-set cross-checks passed",flush=True)
picks,dead = greedy(R,C,ptr,col,L)
np.save(work/"greedy.npy",picks)
d,u,digest = verify(R,C,picks)
print("first dead (center orbit count, covered row count, packed row):",dead)
print("maximal pack: orbit count, length-3 covered/missing, length-5 distinct:",
      len(picks),d,len(R)-d,u)
print("actual length-4 centers, distinct transposition products:",13*len(picks),13*(d+u))
print("chosen arities:",sorted(Counter(map(int,arity[picks])).items()))
print("ordered center list SHA256:",digest)
```
