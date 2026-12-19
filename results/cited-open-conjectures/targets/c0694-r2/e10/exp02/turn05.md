```python
import itertools as it
import hashlib
import time
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = time.monotonic()
U = np.uint64
I = U(sum(i << (4*i) for i in range(16)))
P = np.array([1 << (4*i) for i in range(16)], dtype=U)
T = list(it.combinations(range(16), 2))
mm = np.arange(65536, dtype=np.int32) & 8191
best = np.argmin(np.stack([((mm << r | mm >> (13-r)) & 8191)
                           for r in range(13)]), axis=0)
wt = np.array([x.bit_count() for x in range(65536)], dtype=np.uint8)
sb = np.array([int(bool(b & 15))+2*int(bool(b >> 4)) for b in range(256)],
              dtype=np.uint16)
lut = np.empty((13,8,256), dtype=U)
for r in range(13):
    g = [(i+r)%13 if i<13 else i for i in range(16)]
    for j in range(8):
        lut[r,j] = [(g[b&15] << (4*g[2*j])) | (g[b>>4] << (4*g[2*j+1]))
                    for b in range(256)]

def octets(x):
    return np.ascontiguousarray(x,dtype=U).view(np.uint8).reshape(-1,8)

def mask(x):
    b = octets(x)
    s = np.zeros(len(b), dtype=np.uint16)
    for j in range(8):
        s |= sb[b[:,j]] << (2*j)
    return s

def conj(x,r):
    b = octets(x)
    z = np.zeros(len(b),dtype=U)
    for j in range(8):
        z |= lut[r,j,b[:,j]]
    return z

def canon(x):
    return conj(x,best[mask(x^I)])

def swap(x,i,j):
    q = ((x>>(4*i)) ^ (x>>(4*j))) & U(15)
    return x ^ (q<<(4*i)) ^ (q<<(4*j))

def find(keys,x):
    j = np.searchsorted(keys,x)
    ok = (j<len(keys)) & (keys[np.minimum(j,len(keys)-1)]==x)
    return ok,j

def ncycles(p):
    seen = 0
    n = 0
    for i in range(len(p)):
        if not (seen>>i & 1):
            n += 1
            while not (seen>>i & 1):
                seen |= 1<<i
                i = p[i]
    return n

def templates(d,k):
    return np.array([p for p in it.permutations(range(k))
                     if all(i!=j for i,j in enumerate(p)) and k-ncycles(p)==d],
                    dtype=np.uint8).reshape(-1,k)

def chunks(k,ps):
    for m in np.flatnonzero((best==0) & (wt==k)):
        a = np.array([i for i in range(16) if int(m)>>i & 1])
        yield I ^ ((a[ps]^a).astype(U) @ P[a])

def shell(d):
    return np.sort(np.concatenate([v for k in range(d+1,2*d+1)
                                   for v in chunks(k,templates(d,k))]))

R,C = shell(3),shell(4)
safe = np.ones(len(C),dtype=bool)
for r in range(1,7):
    safe &= wt[mask(C^conj(C,r))]>4
C = C[safe]
rr,cc = [],[]
for i,j in T:
    ok,idx = find(C,canon(swap(R,i,j)))
    rr.append(np.flatnonzero(ok)); cc.append(idx[ok])
rr,cc = np.concatenate(rr),np.concatenate(cc)
A = coo_matrix((np.ones(len(rr),np.uint8),(rr,cc)),shape=(len(R),len(C))).tocsr()
B = A.tocsc()
ar = np.diff(B.indptr)
m,n = len(R),len(C)
assert (m,n,A.nnz)==(16800,376336,1952328)
L = np.full((n,10),m,dtype=np.int32)
L[np.repeat(np.arange(n),ar),np.arange(B.nnz)-np.repeat(B.indptr[:-1],ar)] = B.indices
er,ec = [],[]
for k in range(5,9):
    ps = templates(4,k)
    dist = np.count_nonzero(ps[:,None,:]!=ps[None,:,:],axis=2)
    a,b = np.nonzero((dist>0)&(dist<=4))
    for v in chunks(k,ps):
        ok,idx = find(C,v)
        keep = ok[a]&ok[b]
        er.append(idx[a[keep]].astype(np.int32))
        ec.append(idx[b[keep]].astype(np.int32))
O = coo_matrix((np.ones(sum(map(len,er)),np.uint8),
                (np.concatenate(er),np.concatenate(ec))),shape=(n,n)).tocsr()
del er,ec,rr,cc
M = mask(R^I)
tail = wt[M & 0xe000]
alive = np.ones(n,bool)
covered = np.zeros(m,bool)
chosen = []
def add(c):
    rows = L[c,L[c]<m]
    assert alive[c] and not covered[rows].any()
    chosen.append(int(c))
    covered[rows] = True
    for r in rows:
        alive[A.indices[A.indptr[r]:A.indptr[r+1]]] = False
    alive[O.indices[O.indptr[c]:O.indptr[c+1]]] = False

def verify(tag):
    cs = C[np.sort(chosen)]
    words = np.concatenate([canon(swap(cs,i,j)) for i,j in T])
    assert len(np.unique(words))==len(words)
    inside,j = find(R,words)
    assert np.array_equal(np.sort(j[inside]),np.flatnonzero(covered))
    print(tag,"centers",len(cs),"covered by moved-tail count 0,1,2,3",
          np.bincount(tail[covered],minlength=4).tolist(),
          "length-5 distinct",int((~inside).sum()),
          "sorted SHA256",hashlib.sha256(cs.astype("<u8").tobytes()).hexdigest(),
          flush=True)

print("row strata",np.bincount(tail).tolist(),flush=True)
# Make the all-edge exception unnecessary: give every marked quartet at
# least one actual 5-cycle parent, checking all 120-neighbor conflicts.
qmask = np.unique(M[wt[M]==4])
assert len(qmask)==140
qrow = np.full(m+1,140,dtype=np.int32)
qrow[np.flatnonzero(wt[M]==4)] = np.searchsorted(qmask,M[wt[M]==4])
five = np.flatnonzero(ar==10)
fq = np.sort(qrow[L[five]],axis=1)[:,:5]
assert np.all(fq<140)
pending = np.ones(141,bool); pending[140] = False
rng = np.random.default_rng(166513)
for _ in range(141):
    if not pending.any():
        break
    fresh = pending[fq] & (np.hstack((np.full((len(fq),1),-1),fq[:,:-1]))!=fq)
    gain = fresh.sum(axis=1)
    gain[~alive[five]] = -1
    assert gain.max()>0
    j = int(rng.choice(np.flatnonzero(gain==gain.max())))
    add(five[j]); pending[fq[j]] = False
assert not pending.any()
verify("all 140 quartet orbits have a 5-cycle")

# Find collision-free extensions on a specified batch. A clause requires
# each primary row once, while every lower row (also outside the batch)
# has capacity one. Same-support conflicts handle the remaining upper
# collisions. A bounded unknown is never recorded as infeasible.
def extend(primary,width,budget):
    primary = np.asarray(primary,dtype=np.int32)
    primary = primary[~covered[primary]]
    if not len(primary): return True
    opts = []
    for r in primary:
        vs = A.indices[A.indptr[r]:A.indptr[r+1]]
        vs = vs[alive[vs]]
        if not len(vs): return False
        opts.append(vs if len(vs)<=width else rng.choice(vs,width,replace=False))
    cols = np.unique(np.concatenate(opts))
    nn = len(cols)
    index = np.zeros(n,dtype=np.int32); index[cols] = np.arange(1,nn+1)
    mat = A[:,cols].tocsr()
    required = np.zeros(m,bool); required[primary] = True
    top = nn
    with Solver(name="cadical195") as s:
        for r in np.flatnonzero(np.diff(mat.indptr)):
            xs = (1+mat.indices[mat.indptr[r]:mat.indptr[r+1]]).tolist()
            if required[r]: s.add_clause(xs)
            if 1<len(xs)<=5:
                for a,b in it.combinations(xs,2): s.add_clause([-a,-b])
            elif len(xs)>5:
                enc = CardEnc.atmost(xs,bound=1,top_id=top,encoding=EncType.seqcounter)
                top = enc.nv
                s.append_formula(enc.clauses)
        for j,c in enumerate(cols,1):
            vs = index[O.indices[O.indptr[c]:O.indptr[c+1]]]
            for k in vs[vs>j]:
                s.add_clause([-j,-int(k)])
        s.conf_budget(budget)
        ans = s.solve_limited()
        if ans is True:
            cs = cols[[v-1 for v in s.get_model() if 0<v<=nn]]
            for c in cs: add(c)
            assert covered[primary].all()
        return ans

for t in (3,2,1,0):
    primary = np.flatnonzero((tail==t)&~covered)
    if not len(primary): continue
    for width in (6,14,32):
        if time.monotonic()-start>190: break
        ans = extend(primary,width,1600)
        print("whole stratum",t,"width",width,"SAT",ans,flush=True)
        if ans is True: break
    if np.any((tail==t)&~covered):
        # Secure scarce rows first; a failed batch is subdivided rather
        # than treating a failed random column sample as an obstruction.
        deg = np.asarray(A.astype(np.int32)@alive.astype(np.int32)).ravel()
        todo = primary[np.argsort(deg[primary],kind="stable")]
        batches = [todo[i:i+100] for i in range(0,len(todo),100)][::-1]
        while batches and time.monotonic()-start<222:
            batch = batches.pop()
            ans = extend(batch,12,350)
            if ans is not True and len(batch)>1:
                k = len(batch)//2
                batches.extend((batch[k:],batch[:k]))
    verify("after stratum "+str(t))
    if time.monotonic()-start>222: break

# Finish the certified subpacking greedily without changing its pins.
deg = np.r_[np.asarray(A.astype(np.int32)@alive.astype(np.int32)).ravel(),0]
while True:
    rows = np.flatnonzero((~covered)&(deg[:m]>0))
    if not len(rows): break
    r = rows[np.argmin(deg[rows])]
    vs = A.indices[A.indptr[r]:A.indptr[r+1]]
    vs = vs[alive[vs]]
    assert len(vs)==deg[r]
    ls = L[vs]
    wgt = np.where(ls<m,1/np.maximum(1,deg[ls]),0).sum(axis=1)
    c = int(vs[np.argmax(wgt)])
    down = L[c,L[c]<m]
    killed = np.unique(np.concatenate(
        [A.indices[A.indptr[j]:A.indptr[j+1]] for j in down]+
        [O.indices[O.indptr[c]:O.indptr[c+1]]]))
    killed = killed[alive[killed]]
    add(c)
    aff = L[killed].ravel()
    np.subtract.at(deg,aff[aff<m],1)
verify("maximal completion")
```
