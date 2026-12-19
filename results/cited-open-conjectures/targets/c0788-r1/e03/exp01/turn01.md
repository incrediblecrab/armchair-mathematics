```python
from itertools import product, combinations_with_replacement
from math import comb
from functools import lru_cache
import numpy as np

# Bit x+5*y represents (x,y) in F_5^2. Enumerate affine orbits for
# one-fiber statistics only; independent changes of orientation are NOT
# treated as equivalences of four-fiber configurations.
F = (1 << 25) - 1
mat = np.array([(a,b,c,d) for a,b,c,d in product(range(5), repeat=4)
                if (a*d-b*c) % 5], dtype=np.int32)
a,b,c,d = np.repeat(mat, 25, axis=0).T
u = np.tile(np.arange(25, dtype=np.int32) % 5, len(mat))
v = np.tile(np.arange(25, dtype=np.int32) // 5, len(mat))
assert len(u) == 12000
lut = np.zeros((5,32,len(u)), dtype=np.uint32)
for y in range(5):
    for pat in range(1,32):
        bit = pat & -pat
        x = bit.bit_length()-1
        dest = (a*x+b*y+u)%5 + 5*((c*x+d*y+v)%5)
        lut[y,pat] = lut[y,pat^bit] | (np.uint32(1) << dest.astype(np.uint32))

keepcols = [sum(1 << p for p in range(25) if p%5 < 5-x) for x in range(5)]
def shift(m, p):
    x,y = p%5, 5*(p//5)
    z = ((m & keepcols[x]) << x) | ((m & (F ^ keepcols[x])) >> (5-x))
    return ((z << y) & F) | (z >> (25-y))

lines = [[sum(1 << (x+5*y) for x,y in product(range(5), repeat=2)
              if (e*x+f*y)%5 == r) for r in range(5)]
         for e,f in [(0,1)] + [(1,s) for s in range(5)]]
@lru_cache(maxsize=100000)
def minproj(mask):
    return min(sum(bool(mask & l) for l in direction) for direction in lines)

def restricted(mask):
    dp = [1]+[0]*10
    n = 0
    while mask:
        bit = mask & -mask
        mask ^= bit
        p = bit.bit_length()-1
        n += 1
        for j in range(min(n,10),0,-1):
            dp[j] |= shift(dp[j-1],p)
    return dp

seen = np.zeros(1 << 25, dtype=bool)
total = [0]*26
orbits = [0]*26
good = [[] for _ in range(26)]
for start in range(0, 1 << 25, 8192):
    todo = np.flatnonzero(~seen[start:start+8192]) + start
    for m0 in todo:
        m = int(m0)
        if seen[m]:
            continue
        masks = (lut[0,m&31] | lut[1,(m>>5)&31] | lut[2,(m>>10)&31] |
                 lut[3,(m>>15)&31] | lut[4,m>>20])
        seen[masks] = True
        n = m.bit_count()
        total[n] += 12000 // np.count_nonzero(masks == m)
        orbits[n] += 1
        dp = restricted(m)
        if not dp[10] & 1:
            good[n].append((m, [z.bit_count() for z in dp],
                            [minproj(z) if z else 0 for z in dp]))
assert total == [comb(25,k) for k in range(26)]
print("size : all affine orbits / orbits without an internal ten-point zero")
print(" ".join(f"{k}:{o}/{len(good[k])}" for k,o in enumerate(orbits)))

# For a choice j_i, write X_i = Sigma_{j_i}(A_i). If the sumset is
# proper, its stabilizer has order 1 or 5. Kneser in the first case
# requires sum |X_i| <= 27. In the second, Kneser in the quotient
# requires sum |proj X_i| <= 7 for the stabilizing direction.
# Both obstructions below are invariant under relative translations.
cards = [np.array([r[1] for r in row], dtype=np.int16) for row in good]
projs = [np.array([r[2] for r in row], dtype=np.int16) for row in good]
profiles = [p for p in combinations_with_replacement(range(22),4) if sum(p)==21]
internal = universal = 0
remaining = []
for p in profiles:
    if any(not good[k] for k in p):
        internal += 1
        continue
    js = np.array([j for j in product(*(range(min(k,10)+1) for k in p))
                   if sum(j)==10 and len({i%2 for i in j})==1],dtype=int)
    assert len(js)
    cs = [cards[k][:,js[:,i]] for i,k in enumerate(p)]
    ps = [projs[k][:,js[:,i]] for i,k in enumerate(p)]
    ids = [np.arange(len(good[k])) for k in p]
    while all(len(x) for x in ids):
        mc = [z[t].min(axis=0) for z,t in zip(cs,ids)]
        mp = [z[t].min(axis=0) for z,t in zip(ps,ids)]
        sc,sp = sum(mc),sum(mp)
        new = []
        for i,t in enumerate(ids):
            forced = ((cs[i][t]+(sc-mc[i]) >= 28) &
                      (ps[i][t]+(sp-mp[i]) >= 8)).any(axis=1)
            new.append(t[~forced])
        stable = all(len(x)==len(y) for x,y in zip(ids,new))
        ids = new
        if stable:
            break
    if not all(len(x) for x in ids):
        universal += 1
    else:
        remaining.append((p,tuple(map(len,ids))))
print("sorted profiles:",len(profiles),"excluded internally:",internal,
      "excluded by translation-independent pruning:",universal,
      "remaining:",len(remaining))
for p,r in remaining:
    print(p, "remaining individual affine-orbit counts:", r)
```
