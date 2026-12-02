```python
import itertools as it
from collections import Counter
import numpy as np

def grid(n):
    return np.array(list(it.product(range(n), repeat=3)), dtype=np.int16)

# A mod 4 is recorded as three rows, one image per long source axis.
X4 = grid(4)
par = (X4 % 2) @ [1, 2, 4]
bad = Counter()
for ids in it.combinations(np.flatnonzero(par), 3):
    i,j,k = ids
    if len({par[i],par[j],par[k]}) != 3 or par[i]^par[j]^par[k] == 0:
        continue
    A = X4[list(ids)]
    if not np.any((X4 + ((-X4 @ A) % 4)).sum(axis=1) == 12):
        # Also quotient by permutations of the long target coordinates.
        key = min(tuple(sorted(map(tuple, A[:,q].tolist())))
                  for q in it.permutations(range(3)))
        bad[key] += 1
assert sum(bad.values()) == 120

X = grid(8)
stride = np.array([64,8,1], dtype=np.int16)
P = grid(2)
twists = np.array(list(it.product(range(2), repeat=9)),
                  dtype=np.int16).reshape(-1,3,3)
tshift = (((X[None,:,:]+4*P[:,None,:]) % 8) @ stride)
shortparts = (P @ X.T) % 2
I = np.arange(512)
G = np.column_stack((np.repeat(X,2,axis=0), np.tile([0,1],512)))
mod = np.array([8,8,8,2])
h = [b+((G-b)%mod).sum(axis=1) for b in (0,1)]
# An exchange of gain -1 also suffices, by complementation in UV.
hit = np.zeros((1024,1024),dtype=bool)
for a,b in it.product(h,repeat=2):
    hit |= (abs(a[:,None]-b[None,:]) == 1)

totalA = 14336*512
early = (14336-120)*512*64
killed0 = killed1 = nohit = purebad8 = 0
first = None
per_orbit = []
for key,weight in sorted(bad.items()):
    A = np.array(key,dtype=np.int16) + 4*twists
    AZ = (X[None,:,:] @ A) % 8
    Z = AZ @ stride
    # A pure-long mod-8 seed works at every dyadic exponent >=16.
    no_seed = ~np.any(X.sum(axis=1) + ((-AZ)%8).sum(axis=2) == 24, axis=1)
    purebad8 += weight*int(no_seed.sum())
    orbit_survivors = 0
    for ch,bot in enumerate(shortparts):
        # Take preimage (x,0): F(short axis) is then irrelevant.
        keep = np.flatnonzero(~hit[2*I,2*Z+bot].any(axis=1))
        killed0 += weight*8*(512-len(keep))
        if not len(keep):
            continue
        for v,shift in enumerate(tshift):
            # Now take preimage (x,1): this tests the other half of G.
            Fcode = 2*shift[Z[keep]]+(1-bot)
            wins = hit[2*I+1,Fcode].any(axis=1)
            killed1 += weight*int(wins.sum())
            orbit_survivors += int((~wins).sum())
            if not wins.all() and first is None:
                a = A[keep[np.flatnonzero(~wins)[0]]]
                first = np.column_stack((np.vstack((a,4*P[v])),
                                         np.r_[P[ch],1])).tolist()
    nohit += weight*orbit_survivors
    per_orbit.append((weight,int(no_seed.sum()),orbit_survivors))
assert early+killed0+killed1+nohit == totalA*64
print("C8^3 + C2: D=23, target=24, |UV|=46")
print("aut modulo source S3:",totalA*64,"actual automorphisms:",6*totalA*64)
print("certified by scaled mod-4 seed, then t=0, then t=1:",
      early,killed0,killed1,"no exchange:",nohit,"first survivor columns:",first)
print("exceptional mod-4 orbits under both axis permutations:",len(bad))
print("mod-8 pure-long seed coverage for every dyadic n>=16:",
      totalA-purebad8,"of",totalA,"unordered long-column triples")
print("orbit stats (mod-4 orbit size, seedless mod-8 lifts of representative,"
      " full-test survivors over representative):",sorted(Counter(per_orbit).items()))
```
