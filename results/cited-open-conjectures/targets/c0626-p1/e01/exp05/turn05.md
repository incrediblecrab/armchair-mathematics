```python
from itertools import combinations_with_replacement, product
from collections import Counter
import numpy as np

# Range-two sites: digit 3*b+c represents b*e_(i+1)+c*e_(i+2).
pairs = list(combinations_with_replacement(range(9), 2))
types = np.array([p+q for p in pairs for q in pairs], dtype=int)
m = len(types)
s = np.array([1,1,-1,-1])
J = np.array([[(mask >> j) & 1 for j in range(4)] for mask in range(16)])
ds, us = J.sum(axis=1), (-J @ s) % 3
bs, cs = (types//3 @ J.T) % 3, (types%3 @ J.T) % 3
pure = np.all((types//3 - (types[:,0]//3)[:,None]*s) % 3 == 0, axis=1)
pure &= np.all((types%3 - (types[:,0]%3)[:,None]*s) % 3 == 0, axis=1)
assert m == 2025 and pure.sum() == 9
v = np.arange(3)
dest = 3*((bs[:,:,None] + v) % 3) + cs[:,:,None]
two = np.zeros((m,9,9), dtype=bool)
for j in np.flatnonzero(ds == 2):
    two[np.arange(m)[:,None], 3*us[j]+v, dest[:,j]] = True

# For each local degree, incoming first residue, and admissible set of
# outgoing (b,c) sums, a bitset of all possible exceptional letters E.
groups = sorted(set(zip(map(int,ds), map(int,us))))
def bitset(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
full = (1 << m)-1
nonpure = bitset(~pure)
lut = []
for d,u in groups:
    j = np.flatnonzero((ds==d) & (us==u))
    keys = 3*bs[:,j]+cs[:,j]
    single = [bitset(np.any(keys==k,axis=1)) for k in range(9)]
    t = [0]*512
    for z in range(1,512):
        bit = z & -z
        t[z] = t[z^bit] | single[bit.bit_length()-1]
    lut.append(t)

def direct(q):
    a,b,c,e = q
    dp = np.zeros((16,) + (3,)*7, dtype=np.int32)
    dp[(0,)*8] = 1
    used = 0
    for i,t in enumerate((a,b,c,a,b,c,e)):
        for sj, digit in zip(s,types[t]):
            h = min(used+1,15)
            dp[1:h+1] += np.roll(dp[:h], (sj,digit//3,digit%3),
                                 axis=(1+i,1+(i+1)%7,1+(i+2)%7))
            used += 1
    row = dp[14]
    x = np.unravel_index(row.argmin(),row.shape)
    return int(dp[(15,)+(0,)*7]), int(row.min()), tuple(-int(z)%3 for z in x)

def test(name, prefixes):
    total = len(prefixes)
    cycles, base = Counter(), Counter()
    rep_nonpure_misses = 0
    pending = []
    first_later = None
    bp = 1 << np.arange(9,dtype=np.uint32)
    for off in range(0,total,256):
        abc = prefixes[off:off+256]
        n = len(abc)
        a,b,c = abc.T
        row = np.arange(n)[:,None]
        I = np.broadcast_to(np.eye(9,dtype=bool),(n,9,9))
        # P[start,end] bit d: an indexed path through ABCABC of length d.
        P = I.astype(np.uint32)
        for t in (c,b,a,c,b,a):
            R = np.zeros_like(P)
            for j in range(16):
                u,d = int(us[j]), int(ds[j])
                R[:,3*u:3*u+3,:] |= P[row,dest[t,j]] << d
            P = R
        K = two[a] @ two[b] @ two[c]
        K = K @ K @ K
        H, seen, h = I, {}, 0
        prefix_pure = np.all(pure[abc],axis=1)
        while H.tobytes() not in seen:
            seen[H.tobytes()] = h
            # Prepend (ABC)^(3h), taking two indices at each inserted site.
            if h == 0:
                D = P
            else:
                D = np.zeros_like(P)
                for k in range(9):
                    D |= np.where(H[:,:,k,None], P[:,None,k,:], np.uint32(0))
            F = []
            for u in range(3):
                w = np.zeros((n,9),dtype=np.uint32)
                for vi in range(3):
                    w |= D[:,(np.arange(9)+3*vi)%9,3*u+vi]
                F.append(w)
            codes = np.stack([(((F[u] >> (15-d)) & 1) @ bp)
                              for d,u in groups],axis=1).tolist()
            for i,zz in enumerate(codes):
                good = 0
                for tab,z in zip(lut,zz):
                    good |= tab[z]
                    if good == full:
                        break
                fail = full ^ good
                imp = fail & nonpure if prefix_pure[i] else fail
                if h == 0:
                    base["pure"] += fail.bit_count()-imp.bit_count()
                    base["nonpure"] += imp.bit_count()
                    if off == 0 and i in (0,1,2,3):
                        for e in (0,17,m-1):
                            nc,_,_ = direct((*abc[i],e))
                            assert (nc==0) == bool((fail >> e)&1)
                    if imp and len(pending)<100:
                        copy = imp
                        while copy and len(pending)<100:
                            bit = copy & -copy
                            pending.append((*map(int,abc[i]),bit.bit_length()-1))
                            copy ^= bit
                elif imp and first_later is None:
                    first_later = (7+9*h, (*map(int,abc[i]),(imp&-imp).bit_length()-1))
                rep_nonpure_misses += imp.bit_count()
            H = H @ K
            h += 1
            assert h <= 128
        mu = seen[H.tobytes()]
        cycles[(mu,h-mu)] += n
    print(name, "motifs =",total*m,"exact rank-7 zero-core counts =",dict(base))
    print("prefixes by batch (preperiod,period):",sorted(cycles.items()))
    print("nonpure misses over all insertion representatives:",rep_nonpure_misses,
          "first later restricted miss:",first_later,flush=True)
    lo = None
    for q in pending:
        nc,nw,w = direct(q)
        assert nc == 0
        if lo is None or nw < lo[0]:
            lo = (nw,types[list(q)].tolist(),w)
        if nw == 0:
            break
    if pending:
        print("rank-7 nonpure misses sampled for all appended w; minimum:",lo,flush=True)

# Fully arbitrary range-two A and E in A^6 E.
test("homogeneous with one defect",np.repeat(np.arange(m)[:,None],3,axis=1))

# ABC independently chosen: positives twist toward i+1, negatives toward
# i+2, coefficients arbitrary. E may twist each term in both directions.
split = np.flatnonzero(np.all(types[:,:2]%3==0,axis=1) &
                       np.all(types[:,2:]//3==0,axis=1))
assert len(split)==36
test("split-direction ABC",np.array(list(product(split,repeat=3))))
```
