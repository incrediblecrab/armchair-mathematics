```python
from itertools import combinations
from math import gcd

# Seek compact, independently checkable upper certificates for the nine
# Z/15 cores that survived the first placement-mask bound.
Ds = [
    (0,1,2,3,4,5,6,7,10,11), (0,1,2,3,4,5,6,7,10,12),
    (0,1,2,3,4,5,6,8,10,11), (0,1,2,3,4,5,6,8,10,13),
    (0,1,2,3,4,5,7,8,10,12), (0,1,2,3,4,5,7,8,10,13),
    (0,1,2,3,4,5,7,8,12,13), (0,1,2,3,4,5,7,9,10,12),
    (0,1,2,3,4,6,7,9,11,12),
]
n = 15
Bs = [sorted(set(range(n)) - set(D)) for D in Ds]
units = [u for u in range(1,n) if gcd(u,n)==1]
def place(B,u,t):
    return sum(1 << ((u*x+t)%n) for x in B)
orbits = [[(u,tuple(place(B,u,t) for t in range(n))) for u in units] for B in Bs]

def codewords(columns):
    rows = [sum(1<<j for j,c in enumerate(columns) if c & (1<<i)) for i in range(5)]
    words = [0]
    for row in rows:
        words += [x ^ row for x in words]
    assert len(set(words)) == 32
    return words[1:]

# The columns are X^i mod a monic degree-five binary polynomial,
# optionally with one pair of positions swapped. A certificate is valid
# only when every nonzero codeword meets every listed B-translate.
def columns(g,pair):
    x = 1
    cols = []
    for _ in range(n):
        cols.append(x)
        x <<= 1
        if x & 32:
            x ^= g
    if pair:
        i,j = pair
        cols[i],cols[j] = cols[j],cols[i]
    return cols

left = set(range(len(Bs)))
for allow_swap in (False,True):
    candidates = []
    for g in range(33,64,2):
        for pair in (combinations(range(n),2) if allow_swap else [()]):
            words = codewords(columns(g,pair))
            good = {}
            for i in left:
                for u,blocks in orbits[i]:
                    if all(c & b for b in blocks for c in words):
                        good[i] = u
                        break
            if good:
                candidates.append((g,pair,good))
    while candidates and left:
        g,pair,good = max(candidates,key=lambda v:len(left & v[2].keys()))
        claimed = sorted(left & good.keys())
        if not claimed:
            break
        for i in claimed:
            cols = columns(g,pair)
            # Pull the multiplier back into the coordinate columns and
            # verify on the original B, including wraparound.
            words = codewords([cols[(good[i]*j)%n] for j in range(n)])
            assert all(c & place(Bs[i],1,t) for t in range(n) for c in words)
        print("polynomial bits, swapped positions, (core index, multiplier):",
              g,pair,[(i,good[i]) for i in claimed],flush=True)
        left.difference_update(claimed)
    if not left:
        break
print("cores with explicit 32-word incompatible cosets:",len(Bs)-len(left),
      "already excluded by mask test but lacking this second certificate:",sorted(left))
print("total quotient shapes, overlap-qualified lifts, locally excluded, mask-tested:",
      sum([2,16,72,128,250,770,686,1024,2450,2000,3194,4968]),
      sum([18,96,198,204,258,579,366,420,840,528,690,954]),
      sum([96,198,204,258,579,366,420,840,528,690,954]),18)
```
