```python
from collections import Counter
from fractions import Fraction
from math import gcd

seeds = [((0, 1, 3), (2, 4, 6)), ((0, 1, 2), (4, 5, 6))]

def root_weights(A, C, k, r):
    # Each entry counts actual lifted holes inside the zero-shift block.
    allbits = (1 << (11*k)) - 1
    cols = (1 << k) - 1
    q = (1 << r) - 1
    star = (1 << (r*k)) - 1 - k*q
    dp = {allbits: 1}
    for i in A+C:
        full = sum(cols << (a*k) for a in range(11) if (i-a) % 11 in A)
        marked = sum(1 << (a*k) for a in range(11) if (i-a) % 11 in C)
        states = [(allbits, 1)]
        states.extend((full | (marked << b), q)
                      for b in (range(k) if i in A else (0,)))
        if i in A and star:
            states.append((full, star))
        nxt = Counter()
        for p,w in dp.items():
            for t,v in states:
                nxt[p & t] += w*v
        dp = nxt
    assert all(p & 1 for p in dp) and sum(dp.values()) == 1 << (r*(3*k+3))
    return dp

def shift(mask, a, b, k):
    cols = (1 << k) - 1
    a, b = a % 11, b % k
    out = 0
    for i in range(11):
        row = (mask >> (i*k)) & cols
        out |= (((row << b) | (row >> (k-b))) & cols) << (((i+a) % 11)*k)
    return out

def exact_pool(p, roots, k):
    # Partition by the FIRST common witness of the anchor and the candidate.
    # After translating that witness to zero, roots counts each hole once.
    m = p.bit_count()
    eligible = [(t,w) for t,w in roots.items() if t.bit_count() >= m]
    remaining, earlier, pool = p, 0, 0
    while remaining:
        low = remaining & -remaining
        a,b = divmod(low.bit_length()-1, k)
        forbidden = shift(earlier, -a, -b, k)
        pool += sum(w for t,w in eligible if not (t & forbidden))
        remaining ^= low
        earlier |= low
    return pool

for idx,(A,C) in enumerate(seeds,1):
    for k in (2,3,4,5,6,7,8,9,10,12,13,1):
        worst = (Fraction(0),0,0)
        for r in range(1,8):
            roots = root_weights(A,C,k,r)
            sizes = Counter()
            for p,w in roots.items():
                sizes[p.bit_count()] += w
            target = 1 << (r*(3*k+3))
            for m in sorted(sizes):
                if m < 2:
                    continue
                coarse = m*sum(w for h,w in sizes.items() if h >= m)
                ub = coarse
                if coarse >= target or (k == m and k >= 3 and r == 1):
                    anchors = [p for p in roots if p.bit_count() == m]
                    ub,p = max((exact_pool(p,roots,k),p) for p in anchors)
                    print("refined",idx,k,r,m,"root anchors",len(anchors),
                          "max anchor",hex(p),"coarse/exact/target",
                          coarse,ub,target,flush=True)
                worst = max(worst,(Fraction(ub,target),r,m))
        print("worst certified min-mask>=2 ratio; r,m:",idx,k,*worst,flush=True)

# Check the claimed infinite-tail cutoffs exactly at their worst endpoints.
def tail(k,r):
    return Fraction(1,2**(3*r)) + Fraction(33*k*k,2**(r*(k-1)))
print("tail endpoints",tail(14,1),tail(2,8))
for i,(A,C) in enumerate(seeds,1):
    D = set(A+C)
    overlaps = Counter(len(D & {(v+t)%11 for v in D}) for t in range(1,11))
    print("k=1 nonzero shift overlap histogram",i,sorted(overlaps.items()))
```
