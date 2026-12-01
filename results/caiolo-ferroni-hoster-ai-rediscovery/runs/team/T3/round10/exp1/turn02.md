```python
from fractions import Fraction as Q
from itertools import combinations
from math import comb
import numpy as np

N = 1 << 18
idx = np.arange(N, dtype=np.int32)
slopes = (Q(1), Q(3, 2), Q(2))
patterns = np.array([0, 0, 0, 1, 0, 2, 4, 7], dtype=np.int16)
small_sub = [np.array([j for j in range(i+1) if j & i == j], dtype=np.int32)
             for i in range(512)]

def lattice(profile, z):
    vectors = []
    for side in range(3):
        for s in slopes:
            q = z*s if side == 2 else s
            a, b = q.denominator, q.numerator
            vectors.append(((a,b,0), (a,0,b), (0,a,b))[side])
    dm = np.array([min(2, m.bit_count()) for m in range(512)], dtype=np.int8)
    masks = np.arange(512)
    for i,j,k in combinations(range(9),3):
        a,b,c = vectors[i]
        d,e,f = vectors[j]
        g,h,l = vectors[k]
        if a*(e*l-f*h)-b*(d*l-f*g)+c*(d*h-e*g):
            t = (1<<i)|(1<<j)|(1<<k)
            dm[(masks&t)==t] = 3
    occ = np.zeros(N, dtype=np.int8)
    dirs = np.zeros(N, dtype=np.int16)
    for i,side in enumerate(np.repeat(np.arange(3),profile).tolist()):
        v = (idx >> (3*i)) & 7
        occ += v != 0
        dirs |= patterns[v] << (3*side)
    dim = dm[dirs]
    rank = np.minimum(8, occ+dim)
    cl = idx.copy()
    for i in range(18):
        w = 1<<i
        r = rank.reshape(-1,2*w)
        cl.reshape(-1,2*w)[:,:w] |= (r[:,:w]==r[:,w:]).astype(np.int32)*w
    closed = (cl==idx)
    levels = [np.flatnonzero(closed & (rank==h)) for h in range(9)]
    shared = (dirs & sum(7<<(3*i) for i in range(3) if profile[i]>1)) != 0
    return rank, cl, closed, levels, dim, shared

def labeled_gamma(data):
    rank, cl, closed, levels, dim, shared = data
    loc = np.full(N,-1,dtype=np.int32)
    for layer in levels:
        loc[layer] = np.arange(len(layer))
    # EL label = least added column, with columns in row-major order.
    # States: last label, previous comparison was ascent, ascent count,
    # and kind of first entrance into a proper plane of W.
    cur = np.zeros((18,18,2,4,3),dtype=np.int64)
    assert np.array_equal(levels[1], 1<<np.arange(18))
    cur[np.arange(18),np.arange(18),0,0,0] = 1
    for h in range(1,8):
        F = levels[h]
        nxt = np.zeros((len(levels[h+1]),18,2,4,3),dtype=np.int64)
        upper = cur.sum(axis=(1,2))
        lower = np.zeros_like(upper)
        for j in range(18):
            w = 1<<j
            upper -= cur[:,j].sum(axis=1)
            child = cl[F|w]
            added = child ^ F
            src = np.flatnonzero((added & -added)==w)
            dst = child[src]
            assert np.all(rank[dst]==h+1)
            vals = np.zeros((len(src),2,4,3),dtype=np.int64)
            vals[:,0] = upper[src]
            if h < 7:
                vals[:,1,1:] = lower[src,:3]
            if h < 7:
                enter = (dim[F[src]]==1) & (dim[dst]==2)
                for bucket in (1,2):
                    mark = enter & (shared[F[src]]==(bucket==2))
                    assert not vals[mark,:,:,1:].any()
                    vals[mark,:,:,bucket] = vals[mark,:,:,0]
                    vals[mark,:,:,0] = 0
            np.add.at(nxt[:,j],loc[dst],vals)
            lower += cur[:,j,0]
        cur = nxt
    return cur[0].sum(axis=(0,1)).T

def mobius_chow(data):
    rank, cl, closed, levels, dim, shared = data
    H = np.zeros((N,8),dtype=np.int64)
    H[0,0] = 1
    for h in range(1,9):
        for F in levels[h]:
            F = int(F)
            sub = ((small_sub[F>>9][:,None]<<9) | small_sub[F&511]).ravel()
            # Upper Boolean Mobius transform of "spans F" gives mu(B,F)
            # at every flat B contained in F, by the subset expansion.
            mu = (rank[sub]==h).astype(np.int64)
            for i in range(F.bit_count()):
                w = 1<<i
                p = mu.reshape(-1,2*w)
                p[:,:w] -= p[:,w:]
            sel = np.flatnonzero(closed[sub])
            assert np.all(np.where((h-rank[sub[sel]])%2, -mu[sel], mu[sel])>=0)
            H[F,0] = abs(mu[0])
            for j in range(h-1):
                take = sel[rank[sub[sel]]==j]
                v = abs(mu[take]) @ H[sub[take],:max(1,j)]
                for k in range(1,h-j):
                    H[F,k:k+len(v)] += v
    return tuple(map(int,H[-1]))

expected = {
    (2,2,2): [(9715,1219502,10375076,9729866),(8965,1083402,8996046,8288346)],
    (3,2,1): [(8707,1077869,9137998,8559070),(8142,974739,8089193,7458990)],
    (4,1,1): [(7147,879793,7473771,7022659),(6767,809633,6755191,6264019)],
}
for prof, refs in expected.items():
    for z,ref in zip((Q(1),Q(-1)),refs):
        data = lattice(prof,z)
        part = labeled_gamma(data)
        assert tuple(part.sum(axis=0))==ref
        print(prof, str(z), "gamma by no proper plane / unshared line -> plane / shared line -> plane:",
              part.tolist(), flush=True)
        if prof==(4,1,1) and z==-1:
            H = mobius_chow(data)
            assert H==tuple(sum(ref[i]*comb(7-2*i,k-i) for i in range(4)
                                 if 0<=k-i<=7-2*i) for k in range(8))
            print("Independent Theorem 4.1, all intervals into all flats:",H,flush=True)
```
