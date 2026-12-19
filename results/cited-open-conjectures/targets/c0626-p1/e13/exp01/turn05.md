```python
from itertools import product, permutations
from collections import Counter, defaultdict
from math import comb
import numpy as np

# Classify orientation cubes of up to nine disjoint within-layer pairs.
# All fifteen matching constraints are imposed on the SAME orientations.
# Include dependent and repeated directions, not just independent bases.
p = 3**np.arange(5, dtype=np.int16)
v = np.arange(243, dtype=np.int16)[:, None] // p % 3
V = np.column_stack((v, -v.sum(axis=1) % 3))
add = ((v[:, None] + v[None, :]) % 3) @ p
sub = ((v[:, None] - v[None, :]) % 3) @ p
neg = sub[0]
dirs = np.flatnonzero(np.arange(243) < neg)
index = {int(x): i for i, x in enumerate(dirs)}

def match(s):
    if not s:
        yield ()
    for i in range(1, len(s)):
        for t in match(s[1:i] + s[i+1:]):
            yield ((s[0], s[i]),) + t

M = list(match(tuple(range(6))))
U = np.zeros(243, dtype=bool)
for m in M:
    U |= np.all([(V[:, a] + V[:, b]) % 3 == 0 for a, b in m], axis=0)
assert len(M) == 15 and U.sum() == 141
hole = ~U
plus = add[dirs]
minus = sub[:, dirs].T
# For each nonzero projective normal, count directions outside its kernel.
# Number of annihilating normals determines the exact rank.
nz = (v[dirs] @ v[dirs].T % 3 != 0).astype(np.int8)
rank_of = {(3**(5-r)-1)//2:r for r in range(6)}

P = np.array(list(permutations(range(6))))
orbits = {}
for d in dirs:
    orb = V[d][P][:, :5] @ p
    orb = set(map(int, np.minimum(orb, neg[orb])))
    orbits[index[min(orb)]] = len(orb)
assert sum(orbits.values()) == 121

marked = Counter()
marked0 = Counter()
centers = Counter()
extrema = {}
mult_types = defaultdict(set)
examples = {}
for root, weight in orbits.items():
    def walk(seq, start, c, normal_counts, mult_root):
        t = len(seq)
        r = rank_of[int(np.count_nonzero(normal_counts == 0))]
        key = (t, r)
        # Mark one OCCURRENCE. Summing orbit size times its multiplicity
        # and dividing by t counts each labeled direction multiset once.
        w = weight * mult_root
        marked[key] += w
        if c[0]:
            marked0[key] += w
        nc = int(c.sum())
        centers[key] += w*nc
        multiplicities = tuple(sorted(Counter(seq).values(), reverse=True))
        mult_types[key].add(multiplicities)
        cocircuit = int(normal_counts[normal_counts > 0].min())
        coloops, rem = divmod(int(np.count_nonzero(normal_counts == 1)), 3**(5-r))
        assert not rem
        # Smallest forced line multiplicity, largest possible minimum
        # cocircuit, fewest coloops, largest number of possible centers.
        vals = (multiplicities[0], cocircuit, coloops, nc)
        if key not in extrema:
            extrema[key] = vals
        else:
            a,b,e,f = extrema[key]
            extrema[key] = min(a,vals[0]),max(b,cocircuit),min(e,coloops),max(f,nc)
        if t >= 6 and (key not in examples or nc > examples[key][0]):
            examples[key] = nc, tuple(int(dirs[i]) for i in seq), int(np.flatnonzero(c)[0])
        if t == 9:
            return
        cs = c[plus[start:]] & c[minus[start:]]
        for j in np.flatnonzero(cs.any(axis=1)):
            i = start + int(j)
            walk(seq+(i,), i, cs[j], normal_counts+nz[i], mult_root+(i==root))

    c = hole[plus[root]] & hole[minus[root]]
    if np.any(c):
        walk((root,), 0, c, nz[root], 1)

print("t rank #direction-multisets-with-a-center #with-zero-center "
      "#(multiset,center) min-max-multiplicity max-girth-of-dual min-coloops max-centers")
for (t,r),n in sorted(marked.items()):
    a,b = marked0[t,r], centers[t,r]
    assert n%t==a%t==b%t==0
    print(t,r,n//t,a//t,b//t,*extrema[t,r])
for t in range(6,10):
    print("t =",t,"possible multiplicity partitions by rank:",
          {r:sorted(mult_types[t,r]) for r in range(1,6) if (t,r) in marked})
print("Long-cube witnesses (number of centers, direction codes, one center):", examples)
assert sum(n for (t,r),n in marked.items() if t==1)==121
assert all(marked[t,5]==0 for t in range(6,10))
```
