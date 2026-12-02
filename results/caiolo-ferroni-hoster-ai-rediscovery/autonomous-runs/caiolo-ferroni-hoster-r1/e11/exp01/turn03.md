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

def rot(d, j):
    return ((d << j) | (d >> (r-j))) & rows

supports = [1 << j for j in range(r)] + [
    rot(p, j) for p in (0b1011, 0b1101) for j in range(r)]
ground = (1 << len(supports)) - 1
internal = [sum(1 << e for e,p in enumerate(supports) if not p & ~d)
            for d in range(rows+1)]
canonical = [min(rot(d,j) for j in range(r)) for d in range(rows+1)]
free = [sum(1 << m for m in range(rows+1) if not m & (1 << j))
        for j in range(r)]
steps = [[(free[j], 1 << j) for j in range(r) if p & (1 << j)]
         for p in supports]

@lru_cache(maxsize=65536)
def forced_elements(matchings):
    forced_rows = sum(1 << j for j in range(r) if not matchings & free[j])
    return internal[forced_rows]

masks, ids = array("I"), array("H")
index, representatives, ranks = {}, [], []
rank_counts = [0]*(r+1)

def record(f, k):
    d = f & rows
    q = k-d.bit_count()
    assert not internal[d] & ~f and (f & ~internal[d]).bit_count() == q
    key = canonical[d], q
    if key not in index:
        index[key] = len(representatives)
        representatives.append(f)
        ranks.append(k)
    masks.append(f)
    ids.append(index[key])
    rank_counts[k] += 1

# Bit m records that the chosen basis can be matched onto row mask m.
# Taking only the least newly closed element gives each flat its greedy basis.
def walk(basis, flat, matchings, k, first):
    record(flat, k)
    if k == r-1:
        return
    todo = (ground ^ flat) & -(1 << first)
    while todo:
        bit = todo & -todo
        todo ^= bit
        e = bit.bit_length()-1
        nxt = 0
        for eligible, shift in steps[e]:
            nxt |= (matchings & eligible) << shift
        assert nxt
        child = basis | bit | forced_elements(nxt)
        assert not flat & ~child
        if not (child & ~flat & (bit-1)):
            walk(basis | bit, child, nxt, k+1, e+1)

print("Direct matching-closure enumeration: r=9, u=v=1", flush=True)
walk(0, 0, 1, 0, 0)
record(ground, r)
forced_elements.cache_clear()
print("labelled flats", len(masks), "by rank", rank_counts,
      "restriction types", len(index), flush=True)
assert rank_counts == [1,27,351,2871,16290,66969,202440,440640,591111,1]

flat_masks = np.frombuffer(masks, dtype=np.uint32)
type_ids = np.frombuffer(ids, dtype=np.uint16)
assert len(np.unique(flat_masks)) == len(masks)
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
        if 0 < k < n:
            mult = int(counts[j])
            for m, a in enumerate(flags[j]):
                flag[(1 << (k-1)) | m] += mult*a
    flags[i] = flag

f = flags[index[rows,0]]
h = f.copy()
s = r-1
for j in range(s):
    for m in range(1 << s):
        if m & (1 << j):
            h[m] -= h[m ^ (1 << j)]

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
factors = p.sqf_list()[1]
negative = sum(mult*q.count_roots(-sp.oo,0) for q,mult in factors)
assert p.eval(0) != 0 and negative == p.degree()
print("maximal chains", f[-1], "G", G, "H*", H)
print("square-free factor degrees and multiplicities",
      [(q.degree(),m) for q,m in factors],
      "negative roots with multiplicity", negative,
      "seconds", round(monotonic()-start,2))
```
