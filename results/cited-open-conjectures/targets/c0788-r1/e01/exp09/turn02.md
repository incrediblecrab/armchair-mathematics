```python
from math import gcd, comb
from itertools import product
import numpy as np

def search(n):
    L, W, N = n//3, 2*n, 2*n*n
    G = list(product(range(n), repeat=2))
    def mate(p):
        return ((1-p[0]) % n, -p[1] % n)
    reps = [p for p in G if p < mate(p)]
    pid = {q:i for i,p in enumerate(reps) for q in (p,mate(p))}
    def bits(m):
        while m:
            b = m & -m
            yield b.bit_length()-1
            m ^= b
    full = (1 << N)-1
    row = full // ((1 << W)-1)
    left = [row*((1 << (W-x))-1) for x in range(W)]
    def shift(b,x,y):
        x %= W
        k = W*(y % n)
        if x:
            m = left[x]
            b = ((b & m) << x) | ((b & (full ^ m)) >> (W-x))
        return (((b << k) & full) | (b >> (N-k))) if k else b
    def append_pairs(b,mask):
        for i in bits(mask):
            x,y = reps[i]
            b |= shift(b,2*x-1,y) | shift(b,1-2*x,-y)
        return b

    # All starts and steps, including nonparallel progressions and steps
    # of order greater than L. Deduplicate by the actual reflection pairs.
    blocks = {}
    for x,y in G:
        for a,b in G:
            m = 0
            for j in range(L):
                m |= 1 << pid[((x+j*a)%n,(y+j*b)%n)]
            if m.bit_count() != L or m in blocks:
                continue
            h = 0
            period = n//gcd(n,a,b)
            for s in range(-L,L+1):
                q,r = divmod(L+s,2)
                lo = q*(q-1)+r*q-L*(L-1)//2
                hi = s*(L-1)-lo
                for t in range(lo,min(hi+1,lo+period)):
                    X = (s*(2*x-1)+2*t*a) % W
                    Y = (s*y+t*b) % n
                    h |= 1 << (X+W*Y)
            assert h == append_pairs(1,m)
            blocks[m] = h
    ms = [m for m,h in blocks.items() if not (h >> n & 1)]
    H = [blocks[m] for m in ms]
    target = [shift(h,n,0) for h in H]
    allids = (1 << len(ms))-1
    occ = [0]*len(reps)
    kill = [0]*N
    for j,m in enumerate(ms):
        flag = 1 << j
        for i in bits(m):
            occ[i] |= flag
        for q in bits(target[j]):
            kill[q] |= flag
    conflict = []
    for m in ms:
        b = 0
        for i in bits(m):
            b |= occ[i]
        conflict.append(b)
    order = sorted(range(N),key=lambda q: -kill[q].bit_count())

    # These bijections commute with p -> z-p and preserve n-point zero sums.
    maps = [lambda x,y:(x+y,y), lambda x,y:(x,y+2*x-1),
            lambda x,y:(x,-y), lambda x,y:(1-x,y),
            lambda x,y:(x+n//2,y), lambda x,y:(x,y+n//2)]
    perms = []
    for f in maps:
        perm = []
        for x,y in reps:
            a,b = f(x,y)
            perm.append(1 << pid[(a%n,b%n)])
        assert len(set(perm)) == len(reps)
        perms.append(perm)
    def orbit(m):
        seen, stack = {m}, [m]
        while stack:
            inds = tuple(bits(stack.pop()))
            for perm in perms:
                q = sum(perm[i] for i in inds)
                if q not in seen:
                    seen.add(q)
                    stack.append(q)
        return seen
    visited, anchors = set(), []
    for i,m in enumerate(ms):
        if m not in visited:
            anchors.append(i)
            visited.update(orbit(m))
    assert visited == set(ms)
    print("n",n,"all_AP_pair_blocks",len(blocks),"individually_viable",len(ms),
          "anchor_orbits",len(anchors),flush=True)

    survivors = set()
    orbit_stats = []
    for i in anchors:
        eligible = 0
        for j in bits(allids & ~conflict[i]):
            if not (H[i] & target[j]):
                eligible |= 1 << j
        for j in bits(eligible):
            cc = eligible & ~((2 << j)-1) & ~conflict[j]
            if not cc:
                continue
            ab = append_pairs(H[i],ms[j])
            assert not (ab >> n & 1)
            if cc.bit_count() > 40:
                for q in order:
                    if (ab >> q) & 1:
                        cc &= ~kill[q]
                        if cc.bit_count() <= 40:
                            break
            for k in bits(cc):
                if ab & target[k]:
                    continue
                m = ms[i] | ms[j] | ms[k]
                if m in survivors:
                    continue
                orb = orbit(m)
                survivors.update(orb)
                core = {p for p in G if m >> pid[p] & 1}
                assert len(core) == 2*n
                support = append_pairs(ab,ms[k])
                # Independent integer count from the distinct points.
                dp = np.zeros((n+1,n,n),dtype=object)
                dp[0,0,0] = 1
                for x,y in sorted(core):
                    dp[1:] += np.roll(dp[:-1],(x,y),axis=(1,2))
                assert dp[n].sum() == comb(2*n,n) and dp[n,0,0] == 0
                counts = []
                for x,y in G:
                    if (x,y) in core:
                        continue
                    q = (1-n-2*x)%W + W*((-y)%n)
                    c = dp[n-1,(-x)%n,(-y)%n]
                    assert bool(support >> q & 1) == bool(c)
                    if c == 0:
                        print("COUNTEREXAMPLE n",n,"A",sorted(core | {(x,y)}),
                              "n_point_zero_sum_count",c+dp[n,0,0],flush=True)
                        return True
                    counts.append(c)
                row_pair = False
                for a,b in G:
                    if gcd(a,b,n) != 1:
                        continue
                    heights = {(a*x+b*y)%n for x,y in core}
                    if len(heights) == 2 and gcd(max(heights)-min(heights),n) == 1:
                        row_pair = True
                        break
                orbit_stats.append((len(orb),row_pair,min(counts),max(counts)))
    print("n",n,"distinct_e0_free_cores",len(survivors),
          "outside_extensions",len(survivors)*(n*n-2*n),"uncovered",0,
          "orbits_(size,two_full_rows,min_extension_zero_count,max_extension_zero_count)",
          orbit_stats,flush=True)
    return False

for n in (6,12):
    if search(n):
        break
```
