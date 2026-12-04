```python
from itertools import combinations
from math import comb, isqrt
import os, tempfile
import numpy as np

def bits(xs):
    return sum(1 << x for x in xs)

# One fixed pool: 13 indices in [0,56], at least ten of which are hits
# of 1+24i. No assumption that every possible winner is in this pool.
B = tuple(i for i in range(57) if isqrt(1+24*i)**2 == 1+24*i)
U = sorted(set(range(57)) - set(B))
parts = []
for k in (10, 11, 12):
    left = np.array([bits(c) for c in combinations(B,k)], dtype=np.uint64)
    right = np.array([bits(c) for c in combinations(U,13-k)], dtype=np.uint64)
    parts.append((left[:,None] | right).ravel())
M = np.concatenate(parts)
assert len(M) == sum(comb(12,k)*comb(45,13-k) for k in (10,11,12))
print("benchmark, raw pool:", B, len(M))

for d in range(1,19):
    M = M[(M & (M >> d) & (M >> (2*d)) & (M >> (3*d))) == 0]
print("after removing four squares in arithmetic progression:",len(M))

def pc(x):
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(x)
    x = x - ((x >> 1) & np.uint64(0x5555555555555555))
    x = (x & np.uint64(0x3333333333333333)) + ((x >> 2) & np.uint64(0x3333333333333333))
    return (((x + (x >> 4)) & np.uint64(0x0f0f0f0f0f0f0f0f)) * np.uint64(0x0101010101010101)) >> 56

# For k>=5 the known equalities through N=51 forbid k hits in
# any subprogression of length B(k)-1, including a truncated one.
for k in range(12,4,-1):
    root = 3*k - (2 if k%2 else 1)
    L = (root*root-1)//24
    for d in range(1,56//(k-1)+1):
        for s in range(57-(k-1)*d):
            if s >= d and s+(L-1)*d > 56:
                continue
            w = np.uint64(bits(range(s,min(57,s+L*d),d)))
            M = M[pc(M & w) < k]
print("after short subprogression bounds:",len(M))

old = [(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),
       (0,3,22,25,51,54),(0,1,3,13,53,54),(0,1,23,41,52,54),
       (0,1,2,12,53,55),(0,1,11,30,41,52)]
placements = set()
for S in old:
    for T in (S,tuple(S[-1]-x for x in S)):
        for d in range(1,56//S[-1]+1):
            for s in range(57-d*S[-1]):
                placements.add(bits(s+d*x for x in T))
for w in sorted(placements):
    w = np.uint64(w)
    M = M[(M & w) != w]
M.sort()
print("old placements, remaining pool:",len(placements),len(M))

def pack(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")

P = (11,13,17,19,23,29,31)
ALL = (1<<57)-1
allowed, fail = {}, {}
for p in (7,)+P:
    squares = {j*j%p for j in range(p)}
    nonres = next(j for j in range(1,p) if j not in squares)
    allowed[p] = sorted({bits(i for i in range(57) if (c*(i+t))%p in squares)
                         for c in (1,nonres) for t in range(p)})
    fits = np.zeros(len(M),dtype=bool)
    for w in allowed[p]:
        fits |= ((M & np.uint64(ALL^w)) == 0)
    fail[p] = pack(~fits)
print("full masks failing each prime:", {p:fail[p].bit_count() for p in P})

# Symmetric sextuples have an elliptic quotient that can give an
# exact differential, avoiding numerical determination of its slope.
at = [pack((M & np.uint64(1<<i)) != 0) for i in range(57)]
ranked = []
for h in range(1,112):
    pairs = [(i,h-i) for i in range(57) if i<h-i<57]
    for triple in combinations(pairs,3):
        S = tuple(sorted(x for pair in triple for x in pair))
        w = bits(S)
        contains = at[S[0]]
        for x in S[1:]:
            contains &= at[x]
        if not contains:
            continue
        good = [p for p in (7,)+P if len({x%p for x in S})==6]
        selfbad = [p for p in good if not any(w & ~a == 0 for a in allowed[p])]
        eligible = [p for p in P if p in good and p not in selfbad]
        union = 0
        for p in eligible:
            union |= fail[p]
        n = (contains & union).bit_count()
        if n:
            ranked.append((n,S,tuple(eligible),tuple(selfbad),contains.bit_count()))
ranked.sort(key=lambda t:(-t[0],t[1]))
print("ranked symmetric placements:",len(ranked),"top:",ranked[:12])
print("top with no self-obstruction at any tested good prime:",
      [r for r in ranked if not r[3]][:12])

out = tempfile.mkdtemp(prefix="square57-mask-")
np.save(os.path.join(out,"pool.npy"),M,allow_pickle=False)
print("pool file:",os.path.join(out,"pool.npy"))
```
