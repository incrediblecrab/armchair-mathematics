```python
from itertools import product

# First solve the residue problem with d replaced by its parity.
# A bit at 16*b+x represents (x,b) in C16 x C2, where
# x=sum(2*w_j-1) and b=sum(wt(v_j)) mod 2.
def shift(s, x, b):
    lo, hi = s & 65535, s >> 16
    def rot(y):
        return ((y << x) | (y >> (16-x))) & 65535
    lo, hi = rot(lo), rot(hi)
    return (hi | (lo << 16)) if b else (lo | (hi << 16))

bad = (1 << 8) | (1 << 23) | (1 << 25)
letters = list(product(range(1,16,2), range(2)))
states = {1}
for length in range(1,16):
    states = {t for s in states for x,b in letters
              if not ((t := s | shift(s,x,b)) & bad)}
    print("parity relaxation", length, "target-avoiding states", len(states),
          "max occupied", max(map(int.bit_count,states),default=0))
    if not states:
        break

# For a tag table surviving the d>=7 filter, the images of all
# parity-feasible exceptional subsets of sizes 7,8,9 have weight <=6.
# Determine exactly what those subsets span. By permutation symmetry
# only the weight of the parity-check mask matters.
def rank(vs):
    basis = {}
    for v in vs:
        while v:
            i = v.bit_length()-1
            if i not in basis:
                basis[i]=v
                break
            v ^= basis[i]
    return len(basis)

central = [j for j in range(1<<15) if 7 <= j.bit_count() <= 9]
for t in range(16):
    check = (1<<t)-1   # bit j = 1+wt(v_j) mod 2
    mid = [j for j in central if (j & check).bit_count()%2 == 0]
    print("check weight",t,"central sets",len(mid),"rank",rank(mid),
          "required",15-int(t!=0))
```
