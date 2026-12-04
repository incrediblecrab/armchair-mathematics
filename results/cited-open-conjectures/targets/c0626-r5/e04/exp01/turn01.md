```python
from itertools import product
from math import comb, prod
from collections import Counter

# First handle reductions without invoking the unspecified q=32 exhaustion:
# both formal labels at each site reduce to the same point modulo 32.
# B[v] is the sum of the two reduced capacities, NOT a merged upstairs type.
def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in compositions(n - i, k - 1):
                yield (i,) + tail

print("D64,k0,target,threshold:", 316, 5, 320, 635)
for Btot in (312, 313, 314):
    E = 635 - 2*Btot
    # Five 32-blocks already give a reduced 160-sum. For reduced sites
    # 0,e1,...,e5 this criterion is necessary as well as sufficient.
    # Since Btot >= 312, an avoiding block profile has exactly four blocks.
    parity = [(s, prod(comb(2, x) for x in s))
              for s in product(range(3), repeat=6) if sum(s) == E]
    H = Counter()
    reduced_tables = 0
    profiles = 0
    for h in compositions(4, 6):
        for d in compositions(314 - Btot, 6):
            B = tuple(32*x + 31-y for x, y in zip(h, d))
            assert sum(B) == Btot and sum(x//32 for x in B) == 4
            splits = prod(x+1 for x in B)  # ordered choices (b0,b1) at all sites
            reduced_tables += splits
            profiles += 1
            for s, weight in parity:
                packets = sum((2*x+y)//32 for x, y in zip(B, s))
                H[packets] += weight*splits
    assert sum(H.values()) == reduced_tables*comb(12, E)
    assert min(H) >= 15
    print("B,odd,site profiles,formal reduced tables,upstairs multiplicities by packet count:",
          Btot, E, profiles, reduced_tables, sorted(H.items()))

# Every packet here consists of 32 actual terms at one site; its sum
# belongs to 32G irrespective of its split. Ten of any 15 packet sums
# add to zero by Theorem 2.6 in C2^5 (d=5, 2m=10).
# Independently count indexed solutions, separated by every admissible
# delta, on a nontrivial lift at each of the three reduced lengths.
# With the reduced affine simplex, the quotient forces the selected
# site counts to be 32*t[v]. Thus delta is a common parity for the two
# selected type counts at each site: precisely 64 masks, including zero.
a = (0, 1, 2, 4, 8, 16)         # points 0,e1,...,e5, in bit notation
direction = (21, 14, 19, 7, 25, 30)  # second label = first + 32*direction
for Btot in (312, 313, 314):
    B = (159 - (314-Btot), 31, 31, 31, 31, 31)
    E = 635-2*Btot
    m = []
    for v, x in enumerate(B):
        b1 = (7*v+11) % (x+1)
        m.append((2*(x-b1) + int(2*v < E), 2*b1 + int(2*v+1 < E)))
    assert sum(sum(p) for p in m) == 635
    ways = []
    for m0, m1 in m:
        row = []
        for n in range(0, m0+m1+1, 32):
            w = [0, 0]
            for j in range(max(0,n-m0), min(n,m1)+1):
                w[j%2] += comb(m0, n-j)*comb(m1, j)
            assert sum(w) == comb(m0+m1, n)
            row.append(w)
        ways.append(row)
    N = [0]*64
    for t in compositions(10, 6):
        if any(t[v] >= len(ways[v]) for v in range(6)):
            continue
        base = 0
        for v in range(6):
            if t[v]%2:
                base ^= a[v]
        for mask in range(64):
            carry, w = base, 1
            for v in range(6):
                p = (mask >> v) & 1
                if p:
                    carry ^= direction[v]
                w *= ways[v][t[v]][p]
            if carry == 0:
                N[mask] += w
    assert N[0] == 0 and sum(N) > 0
    print("mixed-parity check: B, ordered m, successful masks, N_even, N320:",
          Btot, m, sum(w > 0 for w in N), N[0], sum(N))
```
