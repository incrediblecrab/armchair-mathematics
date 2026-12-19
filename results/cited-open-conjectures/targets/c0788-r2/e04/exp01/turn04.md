```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np

start = time.monotonic()
T = math.comb(21, 10)
perms = np.array([[(a*j+b) % 5 for j in range(5)]
                  for a in range(1,5) for b in range(5)])

# Rebuild all nonpositive profiles with largest row <= 5. This includes
# the 214 survivors and one extra profile, so no saved file is needed.
def small_profiles():
    levels = [[] for _ in range(22)]
    for h in it.product(range(6), repeat=5):
        if sum(h) <= 21:
            levels[sum(h)].append(h)
    H = [np.array(level, dtype=np.int16) for level in levels]
    keys = [x[:,perms] @ np.array([1296,216,36,6,1]) for x in H]
    F = []
    for m, level in enumerate(levels):
        f = np.zeros((len(level),11,5), dtype=np.int32)
        if not m:
            f[0,0,0] = 1
        else:
            ids = {x:i for i,x in enumerate(levels[m-1])}
            src, dst = [[] for _ in range(5)], [[] for _ in range(5)]
            for i,h in enumerate(level):
                j = next(j for j,v in enumerate(h) if v)
                q = list(h)
                q[j] -= 1
                src[j].append(ids[tuple(q)])
                dst[j].append(i)
            for j in range(5):
                if dst[j]:
                    prev = F[-1][src[j]]
                    f[dst[j]] = prev
                    f[dst[j],1:] += np.roll(prev[:,:-1], j, axis=2)
        F.append(f)
    res = []
    for e in range(11,22):
        o = 21-e
        p2 = sum(math.comb(o,k)*math.comb(e,10-k) for k in range(0,11,2))
        for i in np.flatnonzero(keys[e][:,0] == keys[e].max(axis=1)):
            stab = np.flatnonzero(keys[e][i] == keys[e][i,0])
            ix = np.flatnonzero(keys[o][:,0] == keys[o][:,stab].max(axis=1))
            b = (F[o][ix]*F[e][i,::-1][:,[0,4,3,2,1]]).sum(axis=2)
            s = 18*b[:,::2].sum(axis=1)-3*p2-6*b.sum(axis=1)+T
            for z in np.flatnonzero(s <= 0):
                res.append((levels[e][i]+levels[o][ix[z]],int(s[z])))
    return res

profiles = small_profiles()
assert Counter(max(h) for h,s in profiles) == {4:6, 5:209}

# Branch on row masks by their number of odd horizontal coordinates.
# Within each parity fibre, x mod 5 runs over a SET of c residues.
# Verify the restricted-sum and sumset bounds on all subsets of C5.
C5 = set(range(5))
sets5 = [set(j for j in C5 if mask>>j & 1) for mask in range(32)]
for X in sets5:
    for k in range(len(X)+1):
        possible = {sum(B)%5 for B in it.combinations(X,k)}
        assert len(possible) >= min(5,1+k*(len(X)-k))
    if X:
        for Y in sets5[1:]:
            assert len({(x+y)%5 for x in X for y in Y}) >= min(5,len(X)+len(Y)-1)

# D[b,k,p,y] is the maximum guaranteed width, capped at four, over
# occupancies of k distinct points with x-parity p and height sum y.
# b indexes the lexicographic tuple of odd counts in these rows.
# A width of four guarantees every horizontal sum modulo five.
BAD = -64
def half(rows):
    D = np.full((1,11,2,10), BAD, dtype=np.int8)
    D[0,0,0,0] = 0
    for c,y in rows:
        out = np.full((len(D),c+1,11,2,10), BAD, dtype=np.int8)
        for odd in range(c+1):
            even = c-odd
            for j in range(odd+1):
                for i in range(even+1):
                    k = i+j
                    w = min(4,i*(even-i)+j*(odd-j))
                    v = np.roll(D[:,:11-k], (j%2,k*y%10), axis=(2,3))
                    target = out[:,odd,k:]
                    np.maximum(target, np.where(v<0, BAD, np.minimum(4,v+w)),
                               out=target)
        D = out.reshape(-1,11,2,10)
    return D

def packed(D, right):
    if right:
        D = D[:,::-1][:,:,:, [0,9,8,7,6,5,4,3,2,1]]
    masks = np.stack([D >= (4-t if right else t) for t in range(5)],axis=1)
    return [int.from_bytes(b, "little") for b in
            np.packbits(masks.reshape(len(D),-1), axis=1, bitorder="little")]

def decode(b,rows):
    odds = []
    for c,y in reversed(rows):
        b,r = divmod(b,c+1)
        odds.append(r)
    assert b == 0
    return odds[::-1]

def split_profile(h):
    rows = sorted([(c,(5*(i//5)+6*(i%5))%10) for i,c in enumerate(h) if c],
                  reverse=True)
    halves = [[],[]]
    sizes = [1,1]
    for c,y in rows:
        side = int(sizes[0] > sizes[1])
        halves[side].append((c,y))
        sizes[side] *= c+1
    L,R = halves
    l,r = packed(half(L),False),packed(half(R),True)
    assert [len(l),len(r)] == sizes
    lc,rc = Counter(l),Counter(r)
    bad = sum(n*m for a,n in lc.items() for b,m in rc.items() if not (a&b))
    examples = []
    if bad:
        for i,a in enumerate(l):
            for j,b in enumerate(r):
                if not (a&b):
                    example = sorted((y,c,o) for (c,y),o in
                                     zip(L+R,decode(i,L)+decode(j,R)))
                    examples.append(example)
                    if len(examples)==2:
                        return math.prod(sizes),bad,examples
    return math.prod(sizes),bad,examples

# Check the meet-in-the-middle certificate independently by enumerating
# every legal occupancy for selected parity assignments in one profile.
h0 = profiles[0][0]
rows0 = [(c,(5*(i//5)+6*(i%5))%10) for i,c in enumerate(h0) if c]
cut = len(rows0)//2
L0,R0 = rows0[:cut],rows0[cut:]
l0,r0 = packed(half(L0),False),packed(half(R0),True)
for li,ri in [(0,0),(len(l0)-1,len(r0)-1),(len(l0)//3,len(r0)//2),
              (len(l0)//2,len(r0)//3)]:
    odds = decode(li,L0)+decode(ri,R0)
    opts = [[(i+j,(i+j)*y,j,i*(c-o-i)+j*(o-j))
             for i in range(c-o+1) for j in range(o+1)]
            for (c,y),o in zip(rows0,odds)]
    brute = any(sum(k)==10 and sum(y)%10==0 and sum(p)%2==0 and sum(w)>=4
                for occ in it.product(*opts) for k,y,p,w in [zip(*occ)])
    assert brute == bool(l0[li]&r0[ri])

total = unforced = 0
failed = []
bymax = Counter()
for h,s in profiles:
    tests,bad,examples = split_profile(h)
    total += tests
    unforced += bad
    bymax[max(h)] += tests
    if bad:
        failed.append((h,s,tests,bad,examples))
print("profile classes (one extra tested):",len(profiles))
print("parity assignments by largest row:",sorted(bymax.items()))
print("total / certified / unresolved parity assignments:",total,total-unforced,unforced)
print("completely certified / unresolved profile classes:",len(profiles)-len(failed),len(failed))
for h,s,tests,bad,examples in failed[:15]:
    print("unresolved CRT profile, score, bad/total:",h,s,bad,tests,
          "examples (height,size,odd count):",examples)
print("seconds:",round(time.monotonic()-start,1))
```
