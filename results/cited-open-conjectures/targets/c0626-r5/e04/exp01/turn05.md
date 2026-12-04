```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

# Refine the 10-type cores at packet size 4 in C32^5. Every type
# with b_i >= 24 supplies six packets, now with labels in C8^5.
# Test all lifts, not samples. A zero of 8 or 40 packets suffices.
# Rank < 5 and repeated parities for this core were closed earlier.

n, d = 10, 4
FULL = (1 << 32) - 1
def xor(xs):
    a = 0
    for x in xs:
        a ^= x
    return a

def subsets(cols):
    a = [0]
    for v in cols:
        a += [x ^ v for x in a]
    return a

def orbits():
    extra = [x for x in range(64) if x.bit_count() in (3,5)]
    pool = set(combinations(extra,4))
    perms = [{x:xor(1 << p[i] for i in range(6) if x >> i & 1)
              for x in extra} for p in permutations(range(6))]
    while pool:
        a = min(pool)
        orb = {tuple(sorted(f[x] for x in a)) for f in perms}
        pool -= orb
        yield a,len(orb)

ix = np.arange(32**3,dtype=np.uint32)
cols = [(ix >> (5*i)) & 31 for i in range(3)]
xs = [np.zeros(len(ix),dtype=np.uint32)]
for col in cols:
    xs += [x ^ col for x in xs]

def images(A, emit=False):
    # A[m] is the bitset of allowed XORs on extra columns selected by m.
    if not (A[0] & 1) or not all(A):
        return [] if emit else (0,None)
    good = np.ones(len(ix),dtype=bool)
    for m in range(1,8):
        if A[m] != FULL:
            good &= ((np.uint32(A[m]) >> xs[m]) & 1) != 0
    ids = np.flatnonzero(good)
    opts = np.full(len(ids),FULL,dtype=np.uint32)
    for m in range(8):
        if A[8+m] != FULL:
            lookup = np.array([sum(1 << j for j in range(32)
                                   if A[8+m] >> (v^j) & 1)
                               for v in range(32)],dtype=np.uint32)
            opts &= lookup[xs[m][ids]]
    ii = np.flatnonzero(opts)
    if emit:
        return [tuple(int(c[ids[i]]) for c in cols)+(j,)
                for i in ii for j in range(32) if int(opts[i]) >> j & 1]
    if not len(ii):
        return 0,None
    i = ii[0]
    t = int(opts[i])
    return int(np.unpackbits(opts.view(np.uint8)).sum()), (
        tuple(int(c[ids[i]]) for c in cols)+((t & -t).bit_length()-1,))

def exact_check(p,h,k):
    F = np.zeros((41,8,8,8,8,8),dtype=bool)
    F[(0,)*6] = True
    for a,b,c in zip(p,h,k):
        g = tuple(((a>>j)&1)+2*((b>>j)&1)+4*((c>>j)&1) for j in range(5))
        for _ in range(6):
            F[1:] |= np.roll(F[:-1],g,axis=(1,2,3,4,5))
    return tuple(bool(F[(t,0,0,0,0,0)]) for t in (8,40))

def layers(p, masks):
    L = {}
    for allowed in masks:
        row = [set() for _ in range(n+1)]
        for s in range(1<<n):
            if s & ~allowed == 0:
                row[s.bit_count()].add(p[s])
        L[allowed] = row
    return L

stats = Counter()
by_support = []
example = None
for extra,weight in orbits():
    p = (0,1,2,4,8,16)+tuple(x>>1 for x in extra)
    px = subsets(p)
    w = [s.bit_count() for s in range(1<<n)]
    bits = [[i for i in range(n) if s>>i&1] for s in range(1<<n)]
    sums = [tuple(sum((p[i]>>j)&1 for i in B) for j in range(5)) for B in bits]
    Ulist = [s for s in range(1<<n) if w[s]%2 == 0 and px[s]==0]
    assert len(Ulist) == 16 and len({u>>6 for u in Ulist}) == 16
    allbits = (1<<n)-1
    whole = layers(px,[allbits])[allbits]
    A = [FULL]*16
    for u in Ulist:
        carry = sum(((v//2)&1)<<j for j,v in enumerate(sums[u]))
        for target in (4,20):
            z = (target-w[u])//2
            if 0 <= z <= n:
                for s in whole[z]:
                    A[u>>6] &= ~(1<<(carry^s))
    lifts = images(A,True)
    stats["avoiding mod4 assignments"] += weight*len(lifts)
    if not lifts:
        continue

    # Write a selected count as u_i + 2*p_i' + 4*z_i.
    # cap=6 forbids only the digit triple (1,1,1).
    # At fixed U,P the possible Z are exactly the subsets disjoint
    # from U intersection P. L stores every attainable xor by length.
    L = layers(px,{allbits^(u&s) for u in Ulist for s in range(1<<n)})
    # Cache the parity and length possibilities for the middle digit P.
    index = {}
    for s in range(1<<n):
        index.setdefault((px[s],w[s]),[]).append(s)
    orbit_n = 0
    for hfree in lifts:
        h = (0,)*6+hfree
        hsum = [tuple(sum((h[i]>>j)&1 for i in B) for j in range(5)) for B in bits]
        A8 = [FULL]*16
        for u in Ulist:
            su = tuple(sums[u][j]+2*hsum[u][j] for j in range(5))
            need = sum(((v//2)&1)<<j for j,v in enumerate(su))
            blocked = 0
            for target in (8,40):
                for wp in range(n+1):
                    left = target-w[u]-2*wp
                    if left < 0 or left%4 or left//4 > n:
                        continue
                    for s in index.get((need,wp),()):
                        carry = sum((((su[j]+2*sums[s][j]+4*hsum[s][j])//4)&1)<<j
                                    for j in range(5))
                        for v in L[allbits^(u&s)][left//4]:
                            blocked |= 1<<(carry^v)
            A8[u>>6] = FULL^blocked
        count,k = images(A8)
        if count:
            orbit_n += 1
            if example is None:
                check = exact_check(p,h,(0,)*6+k)
                assert check == (False,False)
                example = (p,h,(0,)*6+k,check)
        elif all(A8):
            assert exact_check(p,h,(0,)*10) != (False,False)
        stats["avoiding mod8 assignments"] += weight*count
    stats["mod4 assignments extendible to mod8"] += weight*orbit_n
    by_support.append((extra,weight,len(lifts),orbit_n))
assert stats["avoiding mod4 assignments"] == 3075
print("normalized 10-type core:",dict(stats))
print("all possible mod8 lifts above mod4 avoiders:",3075*32**4)
print("parity orbit, weight, mod4 avoiders, mod4 parents with avoiding lift:",by_support)
print("first packet-only survivor (low,middle,high bits; 8/40 reachability):",example)
```
