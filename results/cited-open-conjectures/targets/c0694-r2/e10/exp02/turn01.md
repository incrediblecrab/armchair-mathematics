```python
import hashlib
import itertools as it
import math
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix

assert sys.byteorder == "little"
U = np.uint64
I = sum(i << (4*i) for i in range(16))
T = list(it.combinations(range(16), 2))
shifts = np.array([1 << (4*i) for i in range(16)], dtype=U)

# Project coverage onto ordered images of the three fixed labels.
# Every tuple has 78 transpositions fixing it and 42 moving it, so
# the projected matrix is strictly diagonally dominant and invertible.
diag = math.comb(13, 2)
mass, rem = divmod(math.factorial(13), 2*len(T))
assert diag > len(T)-diag and rem == 0 and mass % 13 == 0
# For each tail phase, the number of fixed centers of that phase is
# therefore 0 mod 13. There are exactly 13 pins in total, one per h^i S3.
phase_counts = [x for x in it.product(range(0,14,13), repeat=3)
                if sum(x) == 13 and x[0] >= 1]
assert phase_counts == [(13,0,0)]
print("tuple projection: diagonal, off-diagonal sum, mass, phase counts:",
      diag, len(T)-diag, mass, phase_counts, flush=True)

rot = np.array([[(x+r)%13 if x < 13 else x for x in range(16)]
                for r in range(13)], dtype=int)
masks = np.arange(65536, dtype=np.int32)
lo = masks & 8191
rm = np.stack([(masks & ~8191) | (((lo << r) | (lo >> (13-r))) & 8191)
               for r in range(13)])
best = np.argmin(rm, axis=0).astype(np.uint8)
isrep = best == 0
suppbyte = np.array([int(bool(b & 15)) + 2*int(bool(b >> 4))
                     for b in range(256)], dtype=np.uint16)
wt = np.array([x.bit_count() for x in range(65536)], dtype=np.uint8)
lut = np.empty((13,8,256), dtype=U)
for r in range(13):
    for j in range(8):
        lut[r,j] = [(int(rot[r,b & 15]) << (4*int(rot[r,2*j]))) |
                    (int(rot[r,b >> 4]) << (4*int(rot[r,2*j+1])))
                    for b in range(256)]

def octets(x):
    return np.ascontiguousarray(x, dtype=U).view(np.uint8).reshape(-1,8)

def nonzero_mask(x):
    b = octets(x)
    s = np.zeros(len(b), dtype=np.uint16)
    for j in range(8):
        s |= suppbyte[b[:,j]] << (2*j)
    return s

def conjug(x, r):
    b = octets(x)
    v = np.zeros(len(b), dtype=U)
    for j in range(8):
        v |= lut[r,j,b[:,j]]
    return v

def canon(x):
    return conjug(x, best[nonzero_mask(x ^ U(I))])

def shell(d):
    pieces = []
    for k in range(d+1, 2*d+1):
        template = []
        for p in it.permutations(range(k)):
            if any(j == p[j] for j in range(k)):
                continue
            seen = set()
            cycles = 0
            for j in range(k):
                if j not in seen:
                    cycles += 1
                    while j not in seen:
                        seen.add(j)
                        j = p[j]
            if k-cycles == d:
                template.append(p)
        if not template:
            continue
        template = np.array(template)
        for mask in np.flatnonzero(isrep & (wt == k)):
            a = np.array([j for j in range(16) if int(mask) >> j & 1])
            delta = (a[template] ^ a).astype(U) @ shifts[a]
            pieces.append(delta ^ U(I))
    return np.sort(np.concatenate(pieces))

def swapped(x,i,j):
    q = ((x >> (4*i)) ^ (x >> (4*j))) & U(15)
    return x ^ (q << (4*i)) ^ (q << (4*j))

def lookup(keys, x):
    j = np.searchsorted(keys,x)
    ok = (j < len(keys)) & (keys[np.minimum(j,len(keys)-1)] == x)
    return ok, j

R, C0 = shell(3), shell(4)
assert (len(R), len(C0)) == (16800,376894)
# Distinct even words have a common odd neighbor iff they disagree at
# exactly 3 or 4 positions. Check all nontrivial powers up to inversion.
safe = np.ones(len(C0), dtype=bool)
for r in range(1,7):
    safe &= wt[nonzero_mask(C0 ^ conjug(C0,r))] > 4
C = C0[safe]
print("length 3 rows, length 4 orbits, internally safe, rejected by support:",
      len(R), len(C0), len(C),
      np.bincount(wt[nonzero_mask(C0[~safe] ^ U(I))],minlength=9).tolist(),
      flush=True)

rr, cc = [], []
for i,j in T:
    ok, idx = lookup(C, canon(swapped(R,i,j)))
    rr.append(np.flatnonzero(ok).astype(np.int32))
    cc.append(idx[ok].astype(np.int32))
rr, cc = np.concatenate(rr), np.concatenate(cc)
A = coo_matrix((np.ones(len(rr),np.uint8),(rr,cc)),
               shape=(len(R),len(C))).tocsr()
assert A.nnz == len(rr) and np.all(A.data == 1)
B = A.tocsc()
ar = np.diff(B.indptr)
lower = np.full((len(C),int(ar.max())),-1,dtype=np.int32)
lower[np.repeat(np.arange(len(C)),ar),
      np.arange(B.nnz)-np.repeat(B.indptr[:-1],ar)] = B.indices
degree0 = np.diff(A.indptr)
print("exact inward incidence: entries, row degree range, column arities:",
      A.nnz, (int(degree0.min()),int(degree0.max())),
      dict(zip(*[a.tolist() for a in np.unique(ar,return_counts=True)])),
      flush=True)

# Enumerate identity and every difference of two distinct transpositions.
idp = tuple(range(16))
D = [idp]
for a,b,c in it.combinations(range(16),3):
    for v in [(b,c,a),(c,a,b)]:
        p = list(idp)
        p[a],p[b],p[c] = v
        D.append(p)
for a,b,c,d in it.combinations(range(16),4):
    for v in [(b,a,d,c),(c,d,a,b),(d,c,b,a)]:
        p = list(idp)
        p[a],p[b],p[c],p[d] = v
        D.append(p)
assert len(set(D)) == len(D) == 6581
D = np.array(D,dtype=np.uint8)

def conflicts(c):
    p = int(C[c])
    a = np.array([(p >> (4*j)) & 15 for j in range(16)],dtype=U)
    ok, idx = lookup(C,canon(a[D] @ shifts))
    return np.unique(idx[ok])

alive = np.ones(len(C),dtype=bool)
covered = np.zeros(len(R),dtype=bool)
degree = degree0.copy()
picks = []
first_dead = None
while True:
    rows = np.flatnonzero((~covered) & (degree > 0))
    if not len(rows):
        break
    r = rows[np.argmin(degree[rows])]
    opts = A.indices[A.indptr[r]:A.indptr[r+1]]
    opts = opts[alive[opts]]
    assert len(opts) == degree[r]
    rows_of = lower[opts]
    # Prefer covering other scarce rows; canonical column order breaks ties.
    weights = np.where(rows_of >= 0,
                       1.0/np.maximum(1,degree[rows_of]), 0).sum(axis=1)
    c = int(opts[np.argmax(weights)])
    down = lower[c]
    down = down[down >= 0]
    assert not covered[down].any()
    covered[down] = True
    picks.append(c)
    killed = conflicts(c)
    killed = killed[alive[killed]]
    assert c in killed
    alive[killed] = False
    affected = lower[killed].ravel()
    affected = affected[affected >= 0]
    np.subtract.at(degree, affected, 1)
    if first_dead is None and np.any((~covered) & (degree == 0)):
        dead = np.flatnonzero((~covered) & (degree == 0))[0]
        first_dead = (len(picks),int(covered.sum()),f"{int(R[dead]):016x}")
assert not alive.any()

# Independent certificate: generate all 120 actual products per chosen
# representative, then test distinctness modulo conjugation. Layers 3 and
# 5 have no fixed words, so each distinct orbit here accounts for 13 words.
chosen = C[picks]
products = np.concatenate([canon(swapped(chosen,i,j)) for i,j in T])
assert len(np.unique(products)) == len(products)
inside, ix = lookup(R,products)
assert int(inside.sum()) == int(covered.sum())
assert np.array_equal(np.sort(ix[inside]),np.flatnonzero(covered))
raw = chosen.astype("<u8").tobytes()
print("greedy first dead (centers, covered rows, packed dead row):",first_dead)
print("final center orbits, covered/uncovered row orbits, unique length-5 orbits:",
      len(chosen),int(inside.sum()),len(R)-int(inside.sum()),int((~inside).sum()))
print("expanded length-4 centers and distinct odd products:",
      13*len(chosen),13*len(products))
print("ordered center list SHA256:",hashlib.sha256(raw).hexdigest())
out = Path(tempfile.mkdtemp(prefix="s16-h13-"))/"layer.npz"
np.savez_compressed(out,rows=R,centers=C,lower=lower,picks=np.array(picks))
print("continuation artifact:",out)
```
