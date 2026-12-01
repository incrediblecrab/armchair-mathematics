```python
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix

start = monotonic()
P = np.array([v for v in product(range(3), repeat=3)
              if next((a for a in v if a), 0) == 1], dtype=np.int16)
print("Bit i denotes point P[i]; P =", P.tolist(), flush=True)

A = np.array(list(product(range(3), repeat=9)), dtype=np.int16).reshape(-1, 3, 3)
a, b, c = A[:, 0, :].T
d, e, f = A[:, 1, :].T
g, h, k = A[:, 2, :].T
det = a*(e*k-f*h) - b*(d*k-f*g) + c*(d*h-e*g)
flatA = A.reshape(-1, 9)
A = A[(det % 3 != 0) &
      (flatA[np.arange(len(A)), (flatA != 0).argmax(axis=1)] == 1)]
im = (A @ P.T).transpose(0, 2, 1) % 3
lead = np.take_along_axis(im, (im != 0).argmax(axis=2)[:, :, None], axis=2)
lookup = np.full(27, -1, dtype=np.int16)
lookup[P @ [9, 3, 1]] = np.arange(13)
perm = lookup[((im * lead) % 3) @ [9, 3, 1]]
assert len(perm) == 5616 and perm.min() == 0

def action_table(offset, n):
    tab = np.zeros((1 << n, len(perm)), dtype=np.int16)
    for m in range(1, 1 << n):
        bit = m & -m
        tab[m] = tab[m ^ bit] | (1 << perm[:, offset + bit.bit_length() - 1])
    return tab

lo, hi = action_table(0, 6), action_table(6, 7)
def images(m):
    return lo[m & 63] | hi[m >> 6]

canon = np.full(8192, -1, dtype=np.int16)
singles = []
for m in range(8192):
    if canon[m] < 0:
        canon[images(m)] = m
        singles.append(m)
row = {s: i for i, s in enumerate(singles)}
seen = np.zeros((len(row), 8192), dtype=bool)
pairs, weights, point_reps = [], [], []
for si, s in enumerate(singles):
    ims = images(s)
    fixes_s = ims == s
    for t in range(8192):
        if seen[si, t]:
            continue
        imt = images(t)
        ct = int(canon[t])
        seen[si, imt[fixes_s]] = True
        seen[row[ct], ims[imt == ct]] = True
        keep = np.flatnonzero(fixes_s & (imt == t))
        flip = np.flatnonzero((ims == t) & (imt == s))
        stab = len(keep) + len(flip)
        assert 11232 % stab == 0
        pairs.append((s, t))
        weights.append(11232 // stab)

        # Exchanging the two coordinate planes fixes both diagonals projectively.
        # Contract just the first coordinate representative of each such pair.
        rest = 8191 | (s << 13) | (t << 26)
        marked = 0
        if stab == 1:
            marked = 8191 | (s << 26) | (t << 39)
        else:
            while rest:
                bit = rest & -rest
                j = bit.bit_length() - 1
                mode, u = divmod(j, 13)
                marked |= 1 << (u + (0 if mode == 0 else 13*(mode+1)))
                swapped_mode = 0 if mode == 0 else 3-mode
                orb = np.concatenate((perm[keep, u] + 13*mode,
                                      perm[flip, u] + 13*swapped_mode))
                obits = sum(1 << int(z) for z in np.unique(orb))
                assert obits & bit and obits & rest == obits
                rest ^= obits
        point_reps.append(marked)

N = len(pairs)
assert seen.all() and sum(weights) == 2**26
assert sum(w*(26+s.bit_count()+t.bit_count())
           for w, (s,t) in zip(weights,pairs)) == 39*2**26
print("Single-mask orbits, pair orbits, marked point orbits, ordered-pair mass:",
      len(singles), N, sum(m.bit_count() for m in point_reps), sum(weights),
      flush=True)

# Enumerate all ambient subspaces as kernels of RREF matrices.  The least
# ambient dimension producing a given trace is precisely its matroid rank.
Z = np.zeros_like(P)
cols = np.vstack((np.hstack((P,Z)), np.hstack((Z,P)),
                  np.hstack((P,P)), np.hstack((P,(-P) % 3))))
forms = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
hp = [int.from_bytes(r.tobytes(), "little") for r in
      np.packbits(forms @ cols.T % 3 == 0, axis=1, bitorder="little")]
pow3 = [3**(5-i) for i in range(6)]
full = (1 << 52)-1
ranks = {}
for rk in range(7):
    for piv in combinations(range(6), 6-rk):
        opts = []
        for p in piv:
            free = [j for j in range(p+1, 6) if j not in piv]
            opts.append([hp[pow3[p] + sum(v*pow3[j] for j,v in zip(free,vals))]
                         for vals in product(range(3), repeat=len(free))])
        for eqs in product(*opts):
            trace = full
            for eq in eqs:
                trace &= eq
            ranks.setdefault(trace, rk)
L = [sorted(m for m,v in ranks.items() if v == i) for i in range(7)]
assert L[0] == [0] and L[1] == [1 << i for i in range(52)] and L[6] == [full]
print("Full lattice rank sizes:", list(map(len,L)), flush=True)

mats = {}
for j in range(1,6):
    upper = np.asarray(L[j], dtype=np.uint64)
    for i in range(j):
        lower = np.asarray(L[i], dtype=np.uint64)
        xx, yy = [], []
        for off in range(0,len(lower),128):
            v = lower[off:off+128,None]
            x,y = np.nonzero((v & upper) == v)
            xx.append(x+off)
            yy.append(y)
        x,y = np.concatenate(xx),np.concatenate(yy)
        mats[i,j] = csr_matrix((np.ones(len(x),dtype=np.int32),(x,y)),
                               shape=(len(lower),len(upper)))

# A full-lattice flat survives with its rank iff the retained points meet
# its difference with EVERY lower cover. The surviving spans, ordered by
# ambient inclusion, are exactly the restriction's lattice (no trace duplicates).
opt = np.array([s | (t << 13) for s,t in pairs], dtype=np.uint32)
on = [int.from_bytes(np.packbits((opt >> j) & 1,bitorder="little").tobytes(),
                     "little") for j in range(26)]
@lru_cache(None)
def hit(m):
    if not m:
        return 0
    bit = m & -m
    return on[bit.bit_length()-1] | hit(m ^ bit)

nb = (N+7)//8
allcases = (1 << N)-1
base = (1 << 26)-1
active = {}
for j in range(1,6):
    cover = mats[j-1,j].tocsc()
    rows = []
    for z,w in enumerate(L[j]):
        ok = allcases
        for v in cover.indices[cover.indptr[z]:cover.indptr[z+1]]:
            diff = w ^ L[j-1][v]
            if not (diff & base):
                ok &= hit(diff >> 26)
        rows.append(ok.to_bytes(nb,"little"))
    active[j] = np.frombuffer(b"".join(rows),dtype=np.uint8).reshape(-1,nb)

def flag_weights(r):
    W = np.zeros((3,1 << (r-1)),dtype=np.int64)
    for s in range(1 << (r-2)):
        if s & (s << 1):
            continue
        comp = ((1 << (r-1))-1) ^ s
        t = comp
        while True:
            W[s.bit_count(),t] += (-1)**((comp^t).bit_count())
            if not t:
                break
            t = (t-1) & comp
    return W

W = [flag_weights(6),flag_weights(5)]
G6 = np.empty((N,3),dtype=np.int64)
G5 = np.empty((N,52,3),dtype=np.int64)
for off in range(0,N,64):
    end = min(N,off+64)
    n = end-off
    flags = {}
    for i in range(5,-1,-1):
        # f[F,T] counts flags of relative proper ranks T in [F,top].
        # Every partial flag extends to an ambient complete flag; even in
        # PG(5,3) there are only 91,611,520 complete flags, so int32 is exact.
        v = np.empty((len(L[i]),1 << (5-i),n),dtype=np.int32)
        v[:,0,:] = 1
        for j in range(i+1,6):
            sums = mats[i,j] @ flags[j].reshape(len(L[j]),-1)
            v[:,1 << (j-i-1)::1 << (j-i),:] = sums.reshape(len(L[i]),-1,n)
        if i:
            live = np.unpackbits(active[i][:,off//8:(end+7)//8],
                                 axis=1,bitorder="little")[:,:n]
            v *= live[:,None,:]
        flags[i] = v
        if i == 1:
            G5[off:end] = np.einsum("at,itb->bia",W[1],v,dtype=np.int64)
        if i == 0:
            G6[off:end] = (W[0] @ v[0]).T

marked = np.array([[(m >> p) & 1 for p in range(52)] for m in point_reps],
                  dtype=bool)
retained = np.stack([np.ones(N,dtype=bool) if p < 26 else
                     ((opt >> (p-26)) & 1).astype(bool) for p in range(52)],axis=1)
assert np.all(~marked | retained)
assert np.array_equal(G5[:,:,0] > 0,retained)

def summarize(name,V,ii,pp):
    g0,g1,g2 = V.T
    assert np.all(V > 0) and np.max(V) <= 91611520
    den = g1*g1
    delta = den-4*g0*g2
    def witness(z):
        i,p = int(ii[z]),int(pp[z])
        return (pairs[i],p,tuple(map(int,V[z])),int(delta[z]),
                str(Fraction(int(delta[z]),int(den[z]))))
    low = high = 0
    for z in range(1,len(V)):
        dz,bz = int(delta[z]),int(den[z])
        if dz*int(den[low]) < int(delta[low])*bz:
            low = z
        if dz*int(den[high]) > int(delta[high])*bz:
            high = z
    print(name, "cases =",len(V),"Delta<0 =",int((delta<0).sum()),
          "Delta=0 =",int((delta==0).sum()), flush=True)
    for label,z in [("min Delta",delta.argmin()),("max Delta",delta.argmax()),
                    ("min Delta/g1^2",low),("max Delta/g1^2",high)]:
        print(label,"((S,T),point,gamma,Delta,Delta/g1^2):",witness(z))
    if (delta < 0).any():
        print("First negative witness:",witness(np.flatnonzero(delta < 0)[0]))
    return delta

D6 = summarize("rank six",G6,np.arange(N),np.full(N,-1))
ii,pp = np.nonzero(marked)
D5 = summarize("rank five, point orbits",G5[ii,pp],ii,pp)
all5 = G5[retained]
print("All retained points before stabilizer reduction:",len(all5),
      "nonpositive discriminants:",
      int(np.count_nonzero(all5[:,1]**2 <= 4*all5[:,0]*all5[:,2])))
for n in (0,6,13,20,26):
    ix = [i for i,(s,t) in enumerate(pairs) if s.bit_count()+t.bit_count()==n]
    print("Optional points, parent orbits, Delta range:",n,len(ix),
          int(D6[ix].min()),int(D6[ix].max()))
ix = [i for i,(s,t) in enumerate(pairs)
      if s.bit_count()==t.bit_count()==6 and (s&t).bit_count()==2]
if ix:
    for i in (min(ix,key=D6.__getitem__),max(ix,key=D6.__getitem__)):
        print("Fixed occupancies (6,6,2):",pairs[i],tuple(map(int,G6[i])),int(D6[i]))
print("Point index = 13*plane+i with planes (u,0),(0,u),(u,u),(u,-u).",
      "Seconds:",round(monotonic()-start,2),flush=True)
```
