```python
from array import array
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
r = 9
rows = (1 << r) - 1

def rotate(d, i):
    return ((d << i) | (d >> (r-i))) & rows

supports = ([1 << i for i in range(r)] +
            [rotate(p, i) for p in (0b1011, 0b1101) for i in range(r)])
ground = (1 << len(supports)) - 1
internal = [sum(1 << e for e, p in enumerate(supports) if not p & ~d)
            for d in range(rows+1)]
canonical = [min(rotate(d, i) for i in range(r)) for d in range(rows+1)]

# Bit m records that some matching of the chosen basis uses exactly row mask m.
unused = [sum(1 << m for m in range(rows+1) if not m & (1 << j))
          for j in range(r)]
steps = [[(unused[j], 1 << j) for j in range(r) if p & (1 << j)]
         for p in supports]

@lru_cache(maxsize=131072)
def forced_ground(matchings):
    d = sum(1 << j for j in range(r) if not matchings & unused[j])
    return internal[d]

masks, types = array("I"), array("H")
index, representatives, ranks = {}, [], []
rank_counts = [0]*(r+1)

def record(f, k):
    d = f & rows
    q = k - d.bit_count()
    assert not internal[d] & ~f and (f & ~internal[d]).bit_count() == q
    key = (canonical[d], q)
    if key not in index:
        index[key] = len(representatives)
        representatives.append(f)
        ranks.append(k)
    masks.append(f)
    types.append(index[key])
    rank_counts[k] += 1

# Greedy basis enumeration. Accept precisely when e is the least newly
# closed element: this gives one path to every flat, with no Hall test.
def enumerate_flats(basis, flat, matchings, k, first):
    record(flat, k)
    if k == r-1:
        return
    todo = (ground & ~flat) & -(1 << first)
    while todo:
        bit = todo & -todo
        todo ^= bit
        e = bit.bit_length()-1
        nxt = 0
        for free, shift in steps[e]:
            nxt |= (matchings & free) << shift
        assert nxt
        newbasis = basis | bit
        # An element not already in the basis is dependent on it iff
        # its support is occupied in every matching saturating the basis.
        child = newbasis | forced_ground(nxt)
        if not (child & ~flat & (bit-1)):
            enumerate_flats(newbasis, child, nxt, k+1, e+1)

enumerate_flats(0, 0, 1, 0, 0)
record(ground, r)
forced_ground.cache_clear()
print("labelled flats", len(masks), "by rank", rank_counts,
      "restriction types", len(index), "seconds", round(monotonic()-start, 2),
      flush=True)
assert rank_counts == [1,27,351,2871,16290,66969,202440,440640,591111,1]

# Compute flag f-vectors by actual ground-set containment. A representative
# suffices: after removing its internal elements, the q remaining elements
# increase rank by exactly q and therefore are coloops of this restriction.
flat_masks = np.frombuffer(masks, dtype=np.uint32)
type_ids = np.frombuffer(types, dtype=np.uint16)
flags = {}
for i in sorted(range(len(index)), key=ranks.__getitem__):
    n = ranks[i]
    flag = [1] + [0]*((1 << max(n-1,0))-1)
    below = (flat_masks & np.uint32(ground ^ representatives[i])) == 0
    counts = np.bincount(type_ids[below], minlength=len(index))
    assert counts[i] == 1
    for j in np.flatnonzero(counts):
        j = int(j)
        k = ranks[j]
        if not 0 < k < n:
            continue
        mult = int(counts[j])
        bit = 1 << (k-1)
        for mask, a in enumerate(flags[j]):
            flag[bit | mask] += mult*a
    flags[i] = flag

f = flags[index[rows,0]]
h = f.copy()
s = r-1
for j in range(s):
    for m in range(1 << s):
        if m & (1 << j):
            h[m] -= h[m ^ (1 << j)]

# Theorem 4.9, independent of the augmented-incidence recurrence.
G = [0]*(s//2+1)
for m in range(1 << (s-1)):
    if not m & (m << 1):
        G[m.bit_count()] += h[((1 << s)-1) ^ m]
H = [sum(c*comb(s-2*i,k-i) for i,c in enumerate(G) if i <= k <= s-i)
     for k in range(s+1)]
assert G == [618364,158341667,2468728320,5292248912,934170172]
assert H == [618364,163288579,3436092514,17576915581,29541156736,
             17576915581,3436092514,163288579,618364]
x = sp.symbols("x")
p = sp.Poly.from_list(H[::-1], gens=x)
print("maximal chains", f[-1], "G", G, "H*", H)
print("H* square-free factor degrees and multiplicities",
      [(q.degree(),m) for q,m in p.sqf_list()[1]],
      "negative roots with multiplicity",
      sum(m*q.count_roots(-sp.oo,0) for q,m in p.sqf_list()[1]),
      "seconds", round(monotonic()-start, 2))
```
