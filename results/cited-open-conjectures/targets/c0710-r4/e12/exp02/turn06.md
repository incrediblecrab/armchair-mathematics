```python
# Convert the u<=10000 search into a uniform lower bound on |q| for a winner.
# Shift the first hit to index 0. At an offset s its later root is >= sqrt(s*q),
# so a gap d has root increment <= sqrt(q)*(sqrt(s+d)-sqrt(s)).
# For even q all roots have the same parity; both increments are then even.
from itertools import combinations
from math import isqrt

def small(H, s, d, T):
    # For q <= H, even the upper bound on the increment is strictly below T.
    z = d*H - T*T
    return z < 0 or z*z < 4*T*T*s*H

def possible(N, target, H, T, residues, witness=False):
    # Last six hit bits, plus six bits for already-used forced-small gaps.
    # A second such gap is covered by the increment search. If two gap-d
    # pairs interleave with start distance k<d, use the two gap-k pairs
    # instead: the first increment is smaller and their start distance is d.
    dp = {1: (1, 1) if witness else 1}
    for i in range(1, N):
        forced = sum(1 << (d-1) for d in range(1, min(i,6)+1)
                     if small(H, i-d, d, T))
        can_hit = residues is None or i%4 in residues
        new = {}
        for state, val in dp.items():
            n = val[0] if witness else val
            skip = (state & ~63) | (state << 1 & 63)
            if n+N-1-i >= target:
                if skip not in new or n > (new[skip][0] if witness else new[skip]):
                    new[skip] = val
            gaps = state & forced
            if can_hit and not ((state >> 6) & gaps):
                mask = (val[1] | 1 << i) if witness else 0
                if n+1 >= target:
                    return mask if witness else True
                take = skip | 1 | (gaps << 6)
                if n+N-i >= target and (take not in new or
                        n+1 > (new[take][0] if witness else new[take])):
                    new[take] = (n+1, mask) if witness else n+1
        dp = new
        if not dp:
            break
    return 0 if witness else False

def legal(H, T, S, residues):
    if residues is not None and any(i%4 not in residues for i in S):
        return False
    return all(sum(i+d in S and small(H,i,d,T) for i in S) <= 1
               for d in range(1,7))

# Cross-check the state compression and pruning against direct mask enumeration.
for H in (1, 70, 180, 400):
    for res in (None, (0,1), (0,3)):
        for target in (4,5,6):
            expected = any(legal(H,5,{0,*C},res)
                           for C in combinations(range(1,12),target-1))
            assert possible(12,target,H,5,res) == expected

for N in (70,77):
    target = 1+sum(isqrt(1+24*i)**2 == 1+24*i for i in range(N))
    bounds = []
    # For odd q the hit offsets mod 4 are contained in {0,1} or {0,3},
    # since the first term is a square and squares are 0 or 1 mod 4.
    for T, res, parity in ((20002,None,0),(10001,(0,1),1),(10001,(0,3),1)):
        lo, hi = 0, 10**8
        while not possible(N,target,hi,T,res):
            hi *= 2
        while hi-lo > 1:
            mid = (hi+lo)//2
            if possible(N,target,mid,T,res):
                hi = mid
            else:
                lo = mid
        H = hi + (hi%2 != parity)
        mask = possible(N,target,H,T,res,True)
        S = {i for i in range(N) if mask >> i & 1}
        assert len(S) == target and 0 in S and legal(H,T,S,res)
        assert not possible(N,target,H-2,T,res)
        bounds.append(H)
        print("N",N,"parity",parity,"allowed residues",res,
              "first parity-compatible step passing mask relaxation",H,
              "relaxation witness (not square certificate)",sorted(S),flush=True)
    print("N",N,"every step with 0 < |q| <=",min(bounds)-1,
          "excluded by the completed increment search",flush=True)
```
