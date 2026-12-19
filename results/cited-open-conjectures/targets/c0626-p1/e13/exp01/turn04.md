```python
from itertools import product, permutations
from collections import Counter
import numpy as np

# Use actual differences of disjoint singleton pairs in common transverse
# layers. All orientations of these pairs belong to the SAME W. Test all
# fifteen matchings jointly; do not assume independent choices of histograms.
p = 3**np.arange(5, dtype=np.int16)
v = np.arange(243, dtype=np.int16)[:, None] // p % 3
V = np.column_stack((v, -v.sum(axis=1) % 3))
add = ((v[:, None] + v[None, :]) % 3) @ p
sub = ((v[:, None] - v[None, :]) % 3) @ p
neg = sub[0]
dirs = np.flatnonzero(np.arange(243) < neg)
assert len(dirs) == 121

def match(s):
    if not s:
        yield ()
    for i in range(1, len(s)):
        for t in match(s[1:i]+s[i+1:]):
            yield ((s[0],s[i]),)+t

M = list(match(tuple(range(6))))
z = np.array([[(V[:,a]+V[:,b]) % 3 for a,b in m] for m in M])
L = np.all(z == 0, axis=1)
assert len(M) == 15 and np.all(L.sum(axis=1) == 27)
U = L.any(axis=0)
print("B size, union of matching kernels, holes:", len(V), U.sum(), (~U).sum())

# In B/L only the first two of the three matched coordinate sums are needed.
codes = z[:,0,:] + 3*z[:,1,:]
cd = np.minimum(codes, (-z[:,0,:])%3 + 3*((-z[:,1,:])%3))
pair_ok = (cd[:,:,None] == cd[:,None,:]) & (cd[:,:,None] != 0)

perms = np.array(list(permutations(range(6))))
rep = {}
for d in dirs:
    orbit = (V[d][perms][:,:5] @ p)
    orbit = set(map(int,np.minimum(orbit,neg[orbit])))
    rep[min(orbit)] = len(orbit)
assert sum(rep.values()) == 121
print("first-direction orbit sizes:", sorted(rep.items()))

# For each independent cube, C is its set of centers all of whose vertices
# miss every matching kernel. No constraint at all is placed on its center.
# A balanced transverse split of the remaining terms gives precisely such a
# center if the original sequence avoids. Using arbitrary centers is safe.
# Fix the first direction up to S6; order the remaining directions by code.
idx = {int(d):i for i,d in enumerate(dirs)}
translations = np.stack((add[dirs],sub[:,dirs].T),axis=0)
maxcent = Counter()
examples = {}
visits = Counter()
positive = Counter()
eligible_stats = Counter()
flat_max = Counter()
def walk(ds,span,cent,start):
    r = len(ds)
    visits[r] += 1
    n = int(cent.sum())
    if n > maxcent[r]:
        maxcent[r] = n
        examples[r] = (ds, int(np.flatnonzero(cent)[0]))
    if n == 0:
        return
    positive[r] += 1
    if r >= 3:
        # How many matchings already have two pair slots in the same
        # nonzero projective direction? In such a matching a split of this
        # cube is itself an eligible pair-removal witness.
        elig = np.zeros(15,dtype=bool)
        for i in range(r):
            for j in range(i):
                elig |= pair_ok[:,ds[i],ds[j]]
        eligible_stats[r,int(elig.sum())] += 1
    if r == 5:
        return
    cand = np.flatnonzero((np.arange(121)>=start) & ~span[dirs])
    if not len(cand):
        return
    nxt = cent[translations[0,cand]] & cent[translations[1,cand]]
    # Zero-center children cannot lead to surviving larger cubes.
    visits[r+1] += int(np.count_nonzero(~nxt.any(axis=1)))
    for i,cc in zip(cand[nxt.any(axis=1)],nxt[nxt.any(axis=1)]):
        d = int(dirs[i])
        ss = span | span[add[d]] | span[sub[:,d]]
        walk(ds+(d,),ss,cc,int(i)+1)

for d in rep:
    ss = np.zeros(243,dtype=bool)
    ss[[0,d,neg[d]]] = True
    c = ~U[add[d]] & ~U[sub[:,d]]
    walk((d,),ss,c,0)
print("independent differences -> maximum avoiding centers:",
      [(r,maxcent[r]) for r in range(1,6)])
print("traversed prefixes / positive-center prefixes:",
      [(r,visits[r],positive[r]) for r in range(1,6)])
print("maximum examples (directions, center; first five coordinates base 3):",examples)
print("eligible matching counts among surviving prefixes:",sorted(eligible_stats.items()))

# A repeated pair direction in a cube instead supplies a WHOLE line.
# Enumerate all linear subspaces of B, and count the affine translates
# completely missed by the union. Record which hole-flats even contain 0.
spaces = {frozenset([0])}
for r in range(6):
    by = Counter()
    for S in spaces:
        ix = np.array(sorted(S))
        centers = ~U[add[:,ix]].any(axis=1)
        assert centers.sum() % len(S) == 0
        by[int(centers.sum())//len(S)] += 1
    print("rank",r,"linear spaces by number of disjoint affine translates:",sorted(by.items()))
    if r < 5:
        new = set()
        for S in spaces:
            ix = np.array(sorted(S))
            for d in dirs:
                if d in S: continue
                new.add(frozenset(S.union(map(int,add[d,ix]),map(int,sub[ix,d]))))
        spaces = new
```
