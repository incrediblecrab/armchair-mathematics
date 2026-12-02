```python
from collections import Counter
from itertools import combinations, product
from math import comb
import numpy as np

p = 11
pts = list(product(range(p), repeat=2))
o, e, f = (0, 0), (1, 0), (0, 1)
rest = [v for v in pts if v not in (o, e, f)]

# In F_11[C_11^2], put X=[e]-1, Y=[f]-1.
# For four distinct sites, the three ways to form two pairs give
# products ([a]-[b])([c]-[d]). Compute their degree-two parts.
def quadratic(a, b, c, d):
    x, y = (a[0]-b[0]) % p, (a[1]-b[1]) % p
    u, v = (c[0]-d[0]) % p, (c[1]-d[1]) % p
    return (y*v % p, (x*v+y*u) % p, x*u % p)

def pivots(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for j in (2, 1, 0):
            if not v[j]:
                continue
            if j not in basis:
                a = pow(v[j], -1, p)
                basis[j] = [a*t % p for t in v]
                break
            a = v[j]
            v = [(s-a*t) % p for s, t in zip(v, basis[j])]
    return tuple(sorted(basis))

# Every four-distinct-site noncollinear block has an affine normalization
# (o,e,f,d). Rank, unlike the specific leading exponents, is invariant.
ranks = Counter()
for d in rest:
    rows = (quadratic(o,e,f,d), quadratic(o,f,e,d), quadratic(o,d,e,f))
    ranks[len(pivots(rows))] += 1
assert ranks == {2: 118}
print("normalized noncollinear quadruples by quadratic rank:", dict(ranks))

# In the ORIGINAL common coordinates each rank-two space has one of
# three pivot pairs. Try all 3^10 ordered possibilities, without assuming
# that the ten quadruples can be normalized simultaneously.
types = list(combinations(range(3), 2))
success = 0
for pattern in product(types, repeat=10):
    bits = 1
    for a,b in pattern:
        bits = (bits << a) | (bits << b)
    success += (bits >> 10) & 1
assert success == 3**10
assert all((-1)**(10-i)*comb(10,i) % p == 1 for i in range(11))
print("patterns attaining leading monomial X^10 Y^10:", success, "/", 3**10)

# If at least 31 terms lie on a line, take just 27. Deleting five
# terms with the prescribed line-coordinate sum leaves a 22-zero.
# Check there are five disjoint triples of distinct sites available.
def partitions(n, top=10, slots=11):
    if n == 0:
        yield ()
    elif slots and top*slots >= n:
        for i in range(min(n, top), 0, -1):
            for tail in partitions(n-i, i, slots-1):
                yield (i,)+tail

clip = Counter(sum(min(5,x) for x in a) for a in partitions(27))
assert min(clip) >= 15
print("27-term line multiplicity partitions:", sum(clip.values()),
      "minimum retained with site cap five:", min(clip))

# Five triples: after independently translating each triple to contain
# zero, propagate ALL possible sumsets in C_11, not just their sizes.
mask = (1 << p)-1
def rot(s, i):
    return ((s << i) | (s >> (p-i))) & mask
states = {1}
for j in range(1, 6):
    states = {s | rot(s,a) | rot(s,b) for s in states
              for a,b in combinations(range(1,p),2)}
    print("line triples:", j, "distinct sumsets:", len(states),
          "minimum size:", min(s.bit_count() for s in states))
assert states == {mask}

# Exercise the specified 12-direction interval sieve on all affinely
# normalized noncollinear supports of five sites with multiplicities 8^5.
# Compute both exact indexed layers on every survivor.
def passing_direction(S):
    x = [v[0] for v in S]
    for h in range(12):
        proj = x if h == 11 else [(y-h*a) % p for a,y in S]
        occ = Counter(proj)
        lo = sum(max(0,(8*r-10+1)//2) for r in occ.values())
        hi = sum(min(4*r,8*r-8) for r in occ.values())
        if lo <= 10 <= hi:
            return True
    return False

def layers(S):
    a = np.zeros((23,p,p),dtype=np.int64)
    a[0,0,0] = 1
    for x,y in S:
        for _ in range(8):
            a[1:] += np.roll(a[:-1], (x,y), axis=(1,2))
    assert int(a[20].sum()) == comb(40,20)
    assert int(a[22].sum()) == comb(40,22)
    return int(a[22,0,0]), int(np.count_nonzero(a[20]))

survivors = 0
sizes = Counter()
least = None
for c,d in combinations(rest,2):
    S = (o,e,f,c,d)
    if not passing_direction(S):
        n22, size20 = layers(S)
        survivors += 1
        sizes[size20] += 1
        if least is None or n22 < least[0]:
            least = (n22, S, size20)
print("8^5 normalized supports:", comb(len(rest),2),
      "failing all 12 directions:", survivors,
      "exact 20-layer sizes on survivors:", dict(sizes),
      "least indexed N22 on survivors, support, |Sigma20|:", least)
```
