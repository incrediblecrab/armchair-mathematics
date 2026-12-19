```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

# Exact projection of the one/full-arc branches. In cyclic order a,W,b,
# all of W is common. A blue edge within W can only go S=(1,2) -> T=(2,3).
# (2,2) is impossible: a level-2 predecessor in N(a) would have to be
# in W, and the same blue edge raises the second level to 3. Z=(1,3)
# is isolated in W. Every T needs an earlier S. Unmatched S's are allowed.
# Saturating the compatible edges is used ONLY to test forced red paths
# on W; it does not prescribe colors in a 40-vertex extension.

profiles = [p for p in product(range(7,10), repeat=3) if sum(p) >= 25]

@lru_cache(None)
def fillable(s,t,h):
    c = s+t+h
    # The partners b and a have ranks 3 and 1, respectively, because
    # c-9>0 supplies a blue matched edge followed by b / preceded by a.
    pa = [x for x in profiles if all(i<=j for i,j in zip((s+h,t,1),x))]
    pb = [x for x in profiles if all(i<=j for i,j in zip((1,s,t+h),x))]
    return any(0 <= 40-sum(x)-sum(y)+c <= c-10 for x in pa for y in pb)

def assignments(c,h):
    m = c-h
    supported = matched = 0
    survivors = []
    for mask in range(1,1<<m,2):  # first non-Z must be S
        s = mask.bit_count()
        if not fillable(s,m-s,h):
            continue
        supported += 1
        free = size = 0
        for i in range(m):
            if mask>>i & 1:
                free += 1
            elif free:
                size += 1
                free -= 1
        if size >= c-9:
            matched += 1
            survivors.append(mask)
    return supported, matched, survivors

def packed_red(m, masks):
    a = np.array(masks,dtype=np.uint32)
    full = (1<<len(masks))-1
    src = [int.from_bytes(np.packbits((a>>i)&1,bitorder='little').tobytes(),'little')
           for i in range(m)]
    # Slot m represents Z. For two nonisolates, their numeric slots are
    # their cyclic ranks, even when the linear cut reverses their order.
    tab = [[full]*(m+1) for _ in range(m+1)]
    for i,j in combinations(range(m),2):
        tab[i][j] = tab[j][i] = full ^ (src[i] & ~src[j])
    return full,tab

def forced_paths(linear,tab,full):
    n = len(linear)
    edge = [[tab[x][y] for x,y in zip(linear,linear[g:])] for g in range(n)]
    # F starts at the left endpoint; G starts at the right endpoint.
    # The other endpoint of the interval need not be used.
    F = G = [[full]*(n-g) for g in range(n)]
    for t in range(2,11):
        A,B = [None]*n,[None]*n
        A[t-2] = B[t-2] = [0]*(n-t+2)
        for g in range(t-1,n):
            A[g] = [a | (e & b) for a,e,b in zip(A[g-1],edge[g],G[g-1][1:])]
            B[g] = [b | (e & a) for b,e,a in zip(B[g-1][1:],edge[g],F[g-1])]
        F,G = A,B
    ident = refl = 0
    for g in range(9,n):
        ident |= F[g][-1]
        refl |= G[g][0]
    return ident,refl

# Check the bit-parallel recurrence against the paper's sorted-subset
# definition, including a cut in the middle and an isolated vertex.
masks = [1,3,11,53,79,115,199,255,339,421]
full,tab = packed_red(10,masks)
order = [3,4,10,5,6,7,8,9,0,1,2]
dp = forced_paths(order,tab,full)
alt = (0,9,1,8,2,7,3,6,4,5)
direct = [0,0]
for subset in combinations(order,10):
    for r,perm in enumerate((alt,tuple(9-i for i in alt))):
        hit = full
        for i,j in zip(perm,perm[1:]):
            hit &= tab[subset[i]][subset[j]]
        direct[r] |= hit
assert dp == tuple(direct)

start = monotonic()
for c in range(12,16):
    # q=c is a full X. For full Y and interior anchor u, q=c-u
    # vertices of W lie after v and before the linear cut.
    cuts = (c,c-1,c-3,c-5)
    counts = {q: Counter() for q in cuts}
    by_h = {q: [] for q in cuts}
    for h in range(19-c):  # h+max(s,t)<=9 implies h<=18-c
        m = c-h
        supported, matched, masks = assignments(c,h)
        if not masks:
            for q in cuts:
                by_h[q].append(0)
            continue
        full,tab = packed_red(m,masks)
        local = Counter()
        for holes in combinations(range(c),h):
            hole = set(holes)
            itr = iter(range(m))
            rank = [m if i in hole else next(itr) for i in range(c)]
            for q in cuts:
                linear = rank[q:]+rank[:q]
                I,R = forced_paths(linear,tab,full)
                good = full ^ (I|R)
                row = counts[q]
                row['sizes_and_support'] += supported
                row['also_matching'] += matched
                row['identity_only_forced'] += (I & ~R).bit_count()
                row['reflection_only_forced'] += (R & ~I).bit_count()
                row['both_forced'] += (I&R).bit_count()
                row['neither_forced'] += good.bit_count()
                local[q] += good.bit_count()
        for q in cuts:
            by_h[q].append(local[q])
    for q in cuts:
        d=counts[q]
        assert d['also_matching'] == sum(d[k] for k in (
            'identity_only_forced','reflection_only_forced','both_forced','neither_forced'))
        print("c",c,"cut",("full X" if q==c else "full Y, u="+str(c-q)),
              dict(d),"survivors by #Z",by_h[q],flush=True)
    print("elapsed",round(monotonic()-start,1),flush=True)
```
