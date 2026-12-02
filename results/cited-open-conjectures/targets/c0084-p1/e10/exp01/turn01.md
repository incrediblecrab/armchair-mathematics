```python
import numpy as np
from scipy import sparse
from functools import lru_cache
from collections import defaultdict, Counter

R = 18
S = "abcd"
G = np.ones((4, 4), dtype=np.int32)
np.fill_diagonal(G, -2)
G[2, 3] = G[3, 2] = 0

def act(A, s):
    return A + A[:, s:s+1] * G[s]

def keys(A):
    return np.ascontiguousarray(A).view("V16").ravel()

# The four coordinates are the simple-coroot pairings of w^{-1}rho.
# Right descents are exactly the negative coordinates.
A = np.ones((1, 4), dtype=np.int32)
starts = [0, 1]
trans = [np.full((1, 4), -1, dtype=np.int32)]
lasts = [np.array([-1], dtype=np.int8)]
parents = [np.array([0], dtype=np.int32)]
maxima = [np.array([False])]
for l in range(1, R+1):
    old = keys(A)
    blocks = []
    for s in range(4):
        B = act(A[A[:, s] > 0], s)
        blocks.append(B[(B[:, :s] > 0).all(axis=1)])
    B = np.concatenate(blocks)
    B = B[np.argsort(keys(B))]
    bk = keys(B)
    assert (bk[1:] != bk[:-1]).all()
    lo = starts[-1]
    T = np.full((len(B), 4), -1, dtype=np.int32)
    for s in range(4):
        ii = np.flatnonzero(B[:, s] < 0)
        kk = keys(act(B[ii], s))
        jj = np.searchsorted(old, kk)
        assert np.array_equal(old[jj], kk)
        T[ii, s] = starts[-2] + jj
        trans[-1][jj, s] = lo + ii
    ss = np.argmax(B < 0, axis=1).astype(np.int8)
    lasts.append(ss)
    parents.append(T[np.arange(len(B)), ss])
    maxima.append((B[:, 2] < 0) & (B[:, 3] < 0))
    trans.append(T)
    starts.append(lo + len(B))
    A = B

N = starts[-1]
rt = np.vstack(trans + [np.full((1, 4), N, np.int32)])
par = np.concatenate(parents)
last = np.concatenate(lasts)
mx = np.concatenate(maxima)
length = np.repeat(np.arange(R+1, dtype=np.int16), np.diff(starts))
wid = np.flatnonzero(mx).astype(np.int32)
K = len(wid)
mid = np.full(N+1, -1, dtype=np.int32)
mid[wid] = np.arange(K)
ml = length[wid]
off = np.searchsorted(ml, np.arange(R+2))
def maximize(v, s):
    h = rt[v, s]
    return np.where(h < 0, N, np.maximum(v, h))
proj = mid[maximize(maximize(np.arange(N, dtype=np.int32), 2), 3)]
del trans, parents, lasts, maxima, blocks, A, B, T

def elem(word):
    v = 0
    for s in word:
        v = int(rt[v, S.index(s)])
        assert v >= 0
    return v

@lru_cache(None)
def word(v):
    if not v:
        return ""
    return word(int(par[v])) + S[last[v]]

def le(v, u):
    while v and length[v] <= length[u]:
        h = rt[v, last[u]]
        if 0 <= h < v:
            v = h
        u = par[u]
    return v == 0

# For a reduced word vs, its single-deletion endpoints are h*s for
# each single deletion h of v, followed by v. Keep nonreduced products.
D = np.empty((1, 0), dtype=np.int32)
rows, cols, labels = [], [], []
for l in range(1, R+1):
    lo, hi = starts[l:l+2]
    pp, ss = par[lo:hi], last[lo:hi]
    H = np.empty((hi-lo, l), dtype=np.int32)
    if l > 1:
        H[:, :-1] = rt[D[pp-starts[l-1]], ss[:, None]]
    H[:, -1] = pp
    D = H
    z = wid[off[l]:off[l+1]]
    h = D[z-lo]
    b = proj[h]
    a = np.broadcast_to(mid[z, None], b.shape)
    ext = a != b
    assert (b >= 0).all() and np.all(ext.sum(axis=1) == l-2)
    # h=t*z=b_max*j. Since c,d commute, t*b_max=z*j.
    p = np.broadcast_to(z[:, None], h.shape)
    for s in (2, 3):
        p = np.where(rt[h, s] > h, rt[p, s], p)
    rows.append(a[ext])
    cols.append(b[ext])
    labels.append(p[ext])

a, b, p = map(np.concatenate, (rows, cols, labels))
assert (ml[b] < ml[a]).all() and np.array_equal(proj[p], a)
def csr(r, c, data):
    return sparse.csr_matrix((data, (r, c)), shape=(K, K))
down = csr(a, b, np.ones(len(a), np.int32))
assert down.nnz == len(a)
up_label = csr(b, a, p+1)
good = mx[p]
eligible_up = csr(b[good], a[good], np.ones(good.sum(), bool))
eligible_down = eligible_up.T.tocsr()
cover = good & (ml[a] == ml[b]+1)
C = csr(a[cover], b[cover], np.ones(cover.sum(), bool))
CT = C.T.tocsr()
CB = {l: C[off[l]:off[l+1], off[l-1]:off[l]] for l in range(3, R+1)}
del a, b, p, rows, cols, labels, D, H, ext, good, cover
print("ball, maxima, external coset edges:", N, K, down.nnz, flush=True)

def ix(M, v):
    return M.indices[M.indptr[v]:M.indptr[v+1]]

def ideals(us, l):
    k = len(us)
    F = sparse.csr_matrix((np.ones(k, bool), (np.arange(k), us-off[l])),
                          shape=(k, off[l+1]-off[l]))
    parts = [sparse.csr_matrix((k, K-off[l+1]), dtype=bool), F]
    for j in range(l, 2, -1):
        F = F @ CB[j]
        parts.append(F)
    return sparse.hstack(parts[::-1], format="csr")

def batches(tops, size=192):
    tops = np.asarray(sorted(tops), dtype=np.int32)
    for l in range(2, R+1):
        sel = tops[(tops >= off[l]) & (tops < off[l+1])]
        for j in range(0, len(sel), size):
            us = sel[j:j+size]
            yield l, us, ideals(us, l)

perms = ["abcd", "bacd", "abdc", "badc"]
@lru_cache(None)
def image(v, i):
    return elem(word(int(v)).translate(str.maketrans(S, perms[i])))
def canon(t):
    return min(tuple(image(int(v), i) for v in t) for i in range(4))

w0, x0, p0, y0 = map(elem, ("abc"*4+"d", "bcacd", "bcacbd", "cacbcacd"))
m0 = int(wid[proj[p0]])
primary = (x0, p0, y0)
assert mx[x0] and mx[y0] and not mx[p0] and le(x0,p0) and not le(y0,m0)

def full_check(u, x, p, y):
    I = {0}
    for s in word(int(u)):
        I.update([int(rt[v, S.index(s)]) for v in I])
    deg = {v: int(length[v]) for v in I}
    ends = []
    for v in I:
        t = 0
        H = []
        for s in word(int(v)):
            j = S.index(s)
            H = [int(rt[h,j]) for h in H] + [t]
            t = int(rt[t,j])
        assert t == v and len(set(H)) == length[v]
        for h in H:
            deg[h] += 1
        if x in H and mx[v]:
            ends.append(v)
    return (len(I), y in I, deg[x], deg[p],
            sorted((word(v), int(length[v]-length[x]), deg[v]) for v in ends))

old = full_check(w0,x0,p0,y0)
print("independent old seed:", old, "m =", word(m0), flush=True)
assert old[1:4] == (True,13,14)
assert [(j,d) for _,j,d in old[4] if d>13] == [(3,14)]

# Reconstruct the logged radius-two family and its single-witness seeds.
centers = {int(mid[image(w0,i)]) for i in range(4)}
near = centers.copy()
for _ in range(2):
    near |= {int(h) for z in near for M in (C, CT) for h in ix(M,z)}
old_pairs, orbit_pairs, seeds = 0, set(), set()
admissible_old = 0
q = np.empty(K, dtype=np.int32)
mark = np.full(K, -1, dtype=np.int32)
for l, us, I in batches(near):
    Z = I.astype(np.int32) @ down
    for i, u in enumerate(us):
        vs = ix(I,i)
        mark[vs] = u
        q[vs] = ml[vs]-l
        sl = slice(Z.indptr[i],Z.indptr[i+1])
        q[Z.indices[sl]] += Z.data[sl]
        assert q[vs].min() == 0
        hits = defaultdict(list)
        for z in vs[q[vs]>0]:
            for x in ix(eligible_down,z):
                if q[x] == 0:
                    hits[int(x)].append(int(z))
        for x, ys in hits.items():
            if len(ys) != 1 or ml[ys[0]]-ml[x] != 3:
                continue
            y = ys[0]
            old_pairs += 1
            orbit_pairs.add(canon((wid[u],wid[x])))
            sl = slice(up_label.indptr[x],up_label.indptr[x+1])
            for m, p1 in zip(up_label.indices[sl],up_label.data[sl]-1):
                if (mark[m] == u and q[m] > 0 and not mx[p1]
                    and length[p1] == ml[x]+1 and not le(wid[y],wid[m])):
                    admissible_old += 1
                    seeds.add(canon((wid[x],p1,wid[y])))
print("old centers, radius<=2, unique jump-three pairs, pair orbits, "
      "admissible cover occurrences, distinct search orbits:",
      len(centers),len(near),old_pairs,len(orbit_pairs),admissible_old,len(seeds),
      flush=True)

spec = [primary] + sorted(seeds-{canon(primary)})
X = np.array([mid[x] for x,p,y in spec])
M = np.array([proj[p] for x,p,y in spec])
Y = np.array([mid[y] for x,p,y in spec])
n = len(spec)
ids = np.arange(n)
accept = np.zeros((K,n), dtype=bool)
blocked = np.zeros_like(accept)
accept[M,ids] = True
blocked[Y,ids] = True
for l in range(2,R+1):
    sl = slice(off[l],off[l+1])
    if l > 2:
        prev = slice(off[l-1],off[l])
        blocked[sl] |= CB[l] @ blocked[prev]
        accept[sl] |= CB[l] @ accept[prev]
    accept[sl] &= ~blocked[sl]
assert accept[M,ids].all()
del blocked

watch, inv = np.unique(np.r_[X,M],return_inverse=True)
wx, wp = inv[:n], inv[n:]
subdown = down[:,watch].tocsr()
# columns: admissible U, qx=0, qp>0, both, both but no positive
# eligible cover, both but no positive eligible edge of any jump
stats = np.zeros((R+1,n,6),dtype=np.int64)
jumpstats = [Counter(), Counter()]
best = {}
for l, us, I in batches(np.flatnonzero(accept.any(axis=1))):
    valid = accept[us]
    qw = (I.astype(np.int32) @ subdown).toarray() + ml[watch] - l
    zx = valid & (qw[:,wx] == 0)
    pp = valid & (qw[:,wp] > 0)
    survive = zx & pp
    for j,V in enumerate((valid,zx,pp,survive)):
        stats[l,:,j] += V.sum(axis=0)
    ii = np.flatnonzero(survive.any(axis=1))
    if not len(ii):
        continue
    Z = I[ii].astype(np.int32) @ down
    for k,i in enumerate(ii):
        u = int(us[i])
        vs = ix(I,i)
        mark[vs] = u
        q[vs] = ml[vs]-l
        sl = slice(Z.indptr[k],Z.indptr[k+1])
        q[Z.indices[sl]] += Z.data[sl]
        for j in np.flatnonzero(survive[i]):
            x = X[j]
            es = ix(eligible_up,x)
            es = es[mark[es]==u]
            pos = es[q[es]>0]
            jump = int(min(ml[pos]-ml[x])) if len(pos) else 0
            stats[l,j,4] += jump != 1
            stats[l,j,5] += not len(pos)
            jumpstats[int(j!=0)][jump] += 1
            key = int(j!=0)
            score = (100 if not jump else jump, -len(pos), -l)
            if key not in best or score > best[key][0]:
                best[key] = (score,j,u)
            if not len(pos):
                x1,p1,y1 = spec[j]
                check = full_check(wid[u],x1,p1,y1)
                assert check[1] is False and check[2]==l<check[3]
                assert all(d==l for _,_,d in check[4])
                print("COUNTEREXAMPLE U,x,p,m,excluded y:",
                      [word(int(v)) for v in (wid[u],x1,p1,wid[M[j]],y1)],
                      "length, full check:",l,check,flush=True)
                raise SystemExit

print("L : primary [admissible, x zero, p positive, both, no pos cover, no pos edge]")
for l in range(2,R+1):
    if stats[l,0,0]:
        print(l,stats[l,0].tolist())
print("totals primary:",stats[:,0].sum(axis=0).tolist(),
      "other distinct seeds:",stats[:,1:].sum(axis=(0,1)).tolist())
print("minimum positive eligible jumps, primary and others:",*[dict(c) for c in jumpstats])
for key,(_,j,u) in best.items():
    x,p,y = spec[j]
    print("verified near miss U,x,p,m,excluded y:",
          [word(int(v)) for v in (wid[u],x,p,wid[M[j]],y)],
          "length, full check:",int(ml[u]),full_check(wid[u],x,p,y))
```
