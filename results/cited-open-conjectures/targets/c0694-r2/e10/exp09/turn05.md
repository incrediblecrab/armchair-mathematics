```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from bisect import bisect_left
from math import factorial

# Extract an actual pin fiber, rather than a comparison-weighted sum,
# for the table attaining all four distinct forbidden shifts in Turn 4.
def magic(j):
    by_index = defaultdict(list)
    for s in combinations(range(j), j//5):
        if sum(s) == j*(j-1)//10:
            mask = sum(1 << x for x in s)
            for x in s:
                by_index[x].append(mask)
    @lru_cache(None)
    def cover(mask):
        if not mask:
            return ()
        for m in by_index[(mask & -mask).bit_length()-1]:
            if mask & m == m:
                tail = cover(mask ^ m)
                if tail is not None:
                    return (m,) + tail
        return None
    sol = cover((1 << j)-1)
    return [next(i for i,m in enumerate(sol) if (m >> x) & 1) for x in range(j)]

A = {j: [d % 5 for d in range(j)] for j in range(1,35)}
for K,j in enumerate((10,15,20,25)):
    A[j+4][K:K+j] = magic(j)
    print("replacement (global label, starting digit, C5 entries):",
          j+4, K, ''.join(map(str,A[j+4][K:K+j])))
assert all(t[0] == 0 for t in A.values())
cap = Counter([0])
for j in range(2,35):
    for i in range(1,j):
        cap[(A[j][j-i] + sum(A[h][1] for h in range(i+1,j))) % 5] += 1
print("identity neighborhood C5 multiplicities:", [cap[c] for c in range(5)],
      "available full states per residue:", 126)

# Fix ordinary word positions 30..34 to (34,1,2,3,4).
# For the first 29 positions use core labels 1..29 = global labels 5..33.
def charge(m,d):
    return A[m+4][4+d]
def rotate(h,c):
    return h[-c:] + h[:-c] if c else h
def conv(h,t):
    return tuple(sum(h[(i-c)%5]*t[c] for c in range(5)) for i in range(5))

# Resolve D5 * D10 into comparisons and then relative orders. Find an
# order with an unbalanced histogram on the low labels by occupied-set DP.
def order_hist(order):
    need = {v: sum(1 << (x-1) for x in order[:k]) for k,v in enumerate(order)}
    @lru_cache(None)
    def dp(mask):
        if mask == 1023:
            return (1,0,0,0,0)
        h = [0]*5
        for x in range(1,11):
            bit = 1 << (x-1)
            if mask & bit or need.get(x,0) & ~mask:
                continue
            d = x-1-(mask & (bit-1)).bit_count()
            t = rotate(dp(mask|bit),charge(x,d))
            for c in range(5):
                h[c] += t[c]
        return tuple(h)
    return dp(0)

orders = {p for a in range(1,5) for b in range(1,10)
          for p in permutations(sorted({a,5,b,10}))
          if p.index(5)<p.index(a) and p.index(10)<p.index(b)}
for order in sorted(orders,key=lambda p:(len(p),p)):
    low = order_hist(order)
    if len(set(low)) > 1:
        break
else:
    raise AssertionError("weighted obstruction did not resolve into comparisons")
total = low
for m in range(11,30):
    cnt = Counter(charge(m,d) for d in range(m))
    total = conv(total,[cnt[c] for c in range(5)])
assert len(set(total)) > 1

# Separate this relative order into its exact position fibers by insertion DP.
F = {(): [1,0,0,0,0]}
for m in range(1,30):
    H = {}
    pin = m in order
    idx = sum(x<m for x in order[:order.index(m)]) if pin else None
    for pos,h in F.items():
        rotations = [rotate(h,c) for c in range(5)]
        for r in range(m):
            k = bisect_left(pos,r)
            if pin and k != idx:
                continue
            q = pos[:k] + ((r,) if pin else ()) + tuple(i+1 for i in pos[k:])
            v = H.setdefault(q,[0]*5)
            t = rotations[charge(m,m-1-r)]
            for c in range(5):
                v[c] += t[c]
    F = H
assert tuple(sum(h[c] for h in F.values()) for c in range(5)) == total
bad = [q for q,h in F.items() if len(set(h))>1]
q = min(bad)
hist = tuple(rotate(F[q],A[34][4]))
target = factorial(29-len(order))//5
assert sum(hist) == 5*target
print("core pin order",order,"unbalanced position fibers",len(bad),"of",len(F))
print("ordinary position -> global ordinary label (1-based):",
      sorted(zip([i+1 for i in q]+[30,31,32,33,34],
                 [x+4 for x in order]+[34,1,2,3,4])))
print("exact pin-fiber C5 histogram:",hist)
print("required count per residue:",target,"deviations:",tuple(v-target for v in hist))
```
