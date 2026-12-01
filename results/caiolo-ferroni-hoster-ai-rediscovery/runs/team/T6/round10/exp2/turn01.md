```python
import itertools as it
import time
from fractions import Fraction
from functools import cache

import numpy as np
from scipy.sparse import coo_matrix, csr_matrix

start = time.monotonic()
q = 5
inv = [0, 1, 3, 2, 4]

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0:
        return 1
    return gaussian(n-1, k-1) + 5**k * gaussian(n-1, k)

class Grass:
    def __init__(self, n, r):
        self.n, self.r = n, r
        self.charts = {}
        off = 0
        for p in it.combinations(range(n), r):
            free = [(i, j) for i in range(r) for j in range(p[i]+1, n) if j not in p]
            I = np.array([i for i,j in free], dtype=np.intp)
            J = np.array([j for i,j in free], dtype=np.intp)
            pw = np.array([5**i for i in range(len(free))], dtype=np.int32)
            end = off + 5**len(free)
            self.charts[p] = off, end, I, J, pw
            off = end
        self.size = off
        assert off == gaussian(n, r)

    def decode(self, p, ids):
        off, _, I, J, pw = self.charts[p]
        M = np.zeros((len(ids), self.r, self.n), dtype=np.int8)
        M[:, np.arange(self.r, dtype=int), list(p)] = 1
        M[:, I, J] = ((ids-off)[:,None] // pw) % 5
        return M

    def encode(self, p, M):
        off, _, I, J, pw = self.charts[p]
        return off + M[..., I, J] @ pw

    def groups(self, ids, batch):
        for p, (off, end, *_) in self.charts.items():
            first, last = np.searchsorted(ids, (off, end))
            for j in range(first, last, batch):
                sl = slice(j, min(j+batch, last))
                yield p, sl, ids[sl]

def orbit_partition(G):
    reps = np.arange(G.size, dtype=np.int32)
    lab = reps
    for g in range(6):
        h = 2*(g%3)
        order = 4 if g < 3 else 2
        image = np.empty(len(reps), dtype=np.int32)
        diag = [1]*6
        diag[h:h+2] = [2,3]
        for p, sl, ids in G.groups(reps, 8192):
            off, end, I, J, pw = G.charts[p]
            if g < 3:
                scale = np.array([diag[j]*inv[diag[p[i]]] % 5 for i,j in zip(I,J)],
                                 dtype=np.int8)
                digits = (((ids-off)[:,None] // pw) % 5).astype(np.int8)
                image[sl] = off + ((digits*scale) % 5) @ pw
                continue
            M = G.decode(p, ids)
            M[:,:,[h,h+1]] = M[:,:,[h+1,h]]
            out = image[sl]
            if h in p and h+1 in p:
                i = p.index(h)
                M[:,[i,i+1],:] = M[:,[i+1,i],:]
                out[:] = G.encode(p, M)
            elif h in p:
                i = p.index(h)
                c = M[:,i,h]
                zero = c == 0
                shifted = tuple(h+1 if j == h else j for j in p)
                out[zero] = G.encode(shifted, M[zero])
                A = M[~zero].copy()
                row = A[:,i,:] * np.array(inv, dtype=np.int8)[c[~zero],None] % 5
                A = (A-A[:,:,h,None]*row[:,None,:]) % 5
                A[:,i,:] = row
                out[~zero] = G.encode(p, A)
            elif h+1 in p:
                out[:] = G.encode(tuple(h if j == h+1 else j for j in p), M)
            else:
                out[:] = G.encode(p, M)
        # Each generator normalizes the subgroup already processed.
        perm = lab[image]
        k = np.arange(len(reps), dtype=np.int32)
        least = np.minimum(k, perm)
        square = perm[perm]
        if order == 4:
            assert np.array_equal(square[square], k)
            least = np.minimum(least, least[square])
        else:
            assert np.array_equal(square, k)
        fix = least == k
        compress = np.cumsum(fix, dtype=np.int32)[least] - 1
        reps, lab = reps[fix], compress[lab]
    sizes = np.bincount(lab, minlength=len(reps)).astype(np.int64)
    assert np.all(256 % sizes == 0)
    return reps, lab, sizes

G = [Grass(6,r) for r in range(7)]
R, L, sizes = [], [], []
for r in range(7):
    reps, lab, sz = orbit_partition(G[r])
    R.append(reps); L.append(lab); sizes.append(sz)
    print("rank, spaces, orbits:", r, G[r].size, len(reps), flush=True)

C = {}
for r in range(1, 7):
    C[r,0] = csr_matrix(np.ones((len(R[r]),1), dtype=np.int64))
    if r > 1:
        K = Grass(r, r-1)
        rr, cc = [], []
        for k, (off,end,*_) in K.charts.items():
            inner = K.decode(k, np.arange(off,end,dtype=np.int32))
            for p, sl, ids in G[r].groups(R[r], min(512,max(1,32768//len(inner)))):
                parent = G[r].decode(p, ids)
                child = (inner[None,:,:,:] @ parent[:,None,:,:]) % 5
                child_pivots = tuple(p[i] for i in k)
                sub_ids = G[r-1].encode(child_pivots, child)
                cc.append(L[r-1][sub_ids].ravel())
                rr.append(np.repeat(np.arange(sl.start, sl.stop, dtype=np.int32),len(inner)))
        i, j = np.concatenate(rr), np.concatenate(cc)
        C[r,r-1] = coo_matrix((np.ones(len(i),dtype=np.int64),(i,j)),
                              shape=(len(R[r]),len(R[r-1]))).tocsr()
        for s in range(r-2,0,-1):
            A = C[r,r-1] @ C[r-1,s]
            divisor = gaussian(r-s,1)
            assert np.all(A.data % divisor == 0)
            A.data //= divisor
            C[r,s] = A
    for s in range(r):
        A = C[r,s]
        assert np.all(np.asarray(A.sum(axis=1)).ravel() == gaussian(r,s))
        assert np.array_equal(A.T @ sizes[r], gaussian(6-s,r-s)*sizes[s])

def atom(a,b):
    return min((a%5,b%5),((-a)%5,(-b)%5))

atoms = sorted({atom(a,b) for a,b in it.product(range(5),repeat=2)})
assert len(atoms) == 13 and atoms[0] == (0,0)
point_atoms = np.zeros((len(R[1]),13), dtype=np.int64)
for p, sl, ids in G[1].groups(R[1],8192):
    for i, v in enumerate(G[1].decode(p,ids)[:,0,:].astype(int),sl.start):
        A,B,W = v[0]*v[1],v[2]*v[3],v[4]*v[5]
        point_atoms[i,atoms.index(atom(A+W,B+W))] = 1
hist = [np.zeros((1,13),dtype=np.int64),point_atoms]
hist.extend(C[r,1] @ point_atoms for r in range(2,7))
print("atom bit order and sizes:", list(zip(atoms,hist[6][0].tolist())), flush=True)
assert sorted(hist[6][0]) == [246]+[280]*6+[330]*6
print("incidence cache complete, seconds:", round(time.monotonic()-start,1), flush=True)

# Permute the three signed products A,B,-W, and optionally multiply all by 2.
perms = set()
for p in it.permutations(range(3)):
    for scale in (1,2):
        images = []
        for a,b in atoms:
            v = (a,b,0)
            images.append(atoms.index(atom(scale*(v[p[0]]-v[p[2]]),
                                           scale*(v[p[1]]-v[p[2]]))))
        perms.add(tuple(images))
canon = list(range(8192))
for perm in perms:
    image = [0]*8192
    for m in range(1,8192):
        bit = m & -m
        image[m] = image[m^bit] | (1 << perm[bit.bit_length()-1])
        canon[m] = min(canon[m],image[m])

@cache
def evaluate(m):
    sel = np.array([(m>>k)&1 for k in range(13)],dtype=np.int64)
    count = [h @ sel for h in hist]
    keep = [np.ones(1,dtype=bool)]
    for r in range(1,7):
        cover = C[r,r-1]
        largest = np.maximum.reduceat(count[r-1][cover.indices],cover.indptr[:-1])
        keep.append(count[r] > largest)
    if not keep[6][0]:
        return None
    flags = [None]
    mu = [np.ones(1,dtype=np.int64)]
    for r in range(1,7):
        F = np.ones((len(R[r]),1<<(r-1)),dtype=np.int64)
        for s in range(1,r):
            F[:,1<<(s-1):1<<s] = C[r,s] @ flags[s]
        flags.append(F*keep[r][:,None])
        mu.append(-sum(C[r,s] @ mu[s] for s in range(r))*keep[r])
    beta = flags[6][0].copy()
    for j in range(5):
        for u in range(32):
            if (u>>j)&1:
                beta[u] -= beta[u^(1<<j)]
    assert np.all(beta >= 0)
    abc = [0,0,0]
    for s in range(16):
        if not s & (s<<1):
            abc[s.bit_count()] += int(beta[31^s])
    assert abc[0] == int(mu[6][0])
    if m == 8191:
        assert abc[0] == 5**15
    return tuple(abc)

def coeff(m):
    return evaluate(canon[m])

def score(m):
    a,b,c = coeff(m)
    return Fraction(4*a*c,b*b)

def delta(m):
    a,b,c = coeff(m)
    return b*b-4*a*c

def detail(m):
    a,b,c = coeff(m)
    return dict(mask=m, atoms=[atoms[i] for i in range(13) if m>>i&1],
                points=sum(int(hist[6][0,i]) for i in range(13) if m>>i&1),
                abc=(a,b,c), ratio=str(score(m)), approx=float(score(m)),
                delta=delta(m), H_half=(a,5*a+b,10*a+3*b+c))

def summarize(name,masks):
    ranked = sorted(m for m in masks if coeff(m) is not None)
    if not ranked:
        print(name,"no rank-six cases",flush=True)
        return []
    ranked.sort(key=score,reverse=True)
    best = ranked[0]
    lo = min(ranked,key=delta)
    print(name, "distinct masks / rank six / symmetry representatives:",
          len(masks),len(ranked),len({canon[m] for m in ranked}),
          "nonpositive coefficient cases:",sum(min(coeff(m))<=0 for m in ranked),
          "minimum Delta:",delta(lo),"at",lo,
          "negative Delta cases:",sum(delta(m)<0 for m in ranked),
          "best ties:",[m for m in ranked if score(m)==score(best)],flush=True)
    print("best:",detail(best),flush=True)
    if delta(lo)<0:
        print("counterexample:",detail(lo),flush=True)
    return ranked

dirs = [(0,1)]+[(1,b) for b in range(5)]
fibres, controls = [1], set()
for u,v in dirs:
    classes = [0,0,0]
    for i,(a,b) in enumerate(atoms):
        z = (u*a+v*b)%5
        classes[0 if z==0 else 1 if z in (1,4) else 2] |= 1<<i
    fibres.append(classes[0]^1)
    controls.update(sum(g for j,g in enumerate(classes) if z>>j&1) for z in range(1,8))
coarse = {sum(g for j,g in enumerate(fibres) if z>>j&1) for z in range(1,128)}
assert len(coarse)==127
coarse_rank = summarize("ratio/base",coarse)
ctrl_rank = summarize("six single-form controls (42 before deduplication)",controls)
initial = coarse | controls
ranked = sorted((m for m in initial if coeff(m) is not None),key=lambda m:(-score(m),m))
seeds = ranked[:8]
# Include all cutoff ties so the experiment does not depend on bit-order tie-breaking.
tied_seeds = [m for m in ranked if score(m)>=score(seeds[-1])]
print("eight seeds (mask, ratio):",[(m,str(score(m))) for m in seeds],
      "including cutoff ties:",tied_seeds,flush=True)
def toggles(seeds):
    return {m ^ sum(1<<j for j in js) for m in seeds for k in (1,2)
            for js in it.combinations(range(1,13),k)} - {0}
fine = toggles(seeds)
fine_ties = toggles(tied_seeds)
fine_rank = summarize("one/two toggles from exactly eight seeds",fine)
if fine != fine_ties:
    summarize("one/two toggles including cutoff ties",fine_ties)
all_rank = summarize("entire search including ties",initial | fine_ties)
a,b,c = coeff(all_rank[0])
old = (15739410250,22724002610,5466716280)
for label,(d,e,f) in [("best single form",coeff(ctrl_rank[0])),("previous joint",old)]:
    print("signed cross difference vs",label,"(new numerator times old denominator minus converse):",
          4*a*c*e**2 - 4*d*f*b**2,flush=True)
print("elapsed seconds:",round(time.monotonic()-start,1),flush=True)
```
