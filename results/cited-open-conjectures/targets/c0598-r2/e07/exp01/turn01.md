```python
from itertools import combinations, permutations, islice
from collections import Counter
import numpy as np

V = list(combinations(range(1, 8), 3))
n = len(V)
full = (1 << n) - 1
def rotate(v):
    return tuple(sorted({1: 2, 2: 3, 3: 1}.get(x, x) for x in v))

orbits = []
oid = {}
for v in V:
    if v not in oid:
        orbit = sorted({v, rotate(v), rotate(rotate(v))})
        for w in orbit:
            oid[w] = len(orbits)
        orbits.append(orbit)
assert sorted(map(len, orbits)) == [1]*5 + [3]*10
assert orbits[0] == [(1, 2, 3)]
# Keep 123 outside U; mask bit j-1 switches orbit j.
key = np.array([0 if oid[v] == 0 else 1 << (oid[v]-1) for v in V], dtype=np.int32)
E = np.array([[set(v).isdisjoint(w) for w in V] for v in V], dtype=np.int32)
base = [sum(int(E[i,j]) << j for j in range(n)) for i in range(n)]

# Count induced P6 vertex sets for every mask. For a six-set with base
# edge code g, tabulate exactly which of its 64 shore assignments give P6.
pairs = list(combinations(range(6), 2))
edgebit = {p: 1 << i for i,p in enumerate(pairs)}
ispath = np.zeros(1 << 15, dtype=np.int16)
for p in permutations(range(6)):
    ispath[sum(edgebit[tuple(sorted(e))] for e in zip(p,p[1:]))] = 1
assert ispath.sum() == 360
codes = np.arange(1 << 15)
W = np.empty((64, len(codes)), dtype=np.int16)
for s in range(64):
    toggle = sum(1 << j for j,(a,b) in enumerate(pairs) if ((s >> a) ^ (s >> b)) & 1)
    W[s] = ispath[codes ^ toggle]

def walsh(a):
    h = 1
    while h < len(a):
        blocks = a.reshape(-1, 2, h, *a.shape[1:])
        lo, hi = blocks[:,0], blocks[:,1]
        old = lo.copy()
        lo += hi
        hi[:] = old - hi
        h *= 2

walsh(W)
# Each local Walsh character maps to the XOR of its orbit keys, including
# cancellation when two of the six vertices are in the same orbit.
even = [s for s in range(64) if s.bit_count() % 2 == 0]
assert not W[[s for s in range(64) if s not in even]].any()
spec = np.zeros(1 << 14, dtype=np.int64)
sixsets = combinations(range(n), 6)
nsix = 0
while chunk := list(islice(sixsets, 24000)):
    v = np.asarray(chunk, dtype=np.intp)
    nsix += len(v)
    g = np.zeros(len(v), dtype=np.int32)
    for j,(a,b) in enumerate(pairs):
        g |= E[v[:,a],v[:,b]] << j
    k = key[v]
    chars = [np.zeros(len(v), dtype=np.int32)]
    for j in range(6):
        chars += [x ^ k[:,j] for x in chars]
    for s in even:
        np.add.at(spec, chars[s], W[s,g])
assert nsix == 1623160
walsh(spec)
assert np.all(spec % 64 == 0)
counts = spec // 64
assert counts.min() >= 0 and counts.max() <= nsix

def graph(m):
    U = sum(1 << i for i,b in enumerate(key.tolist()) if b & m)
    return U, [a ^ ((full ^ U) if U & (1 << i) else U) for i,a in enumerate(base)]

def connected(A):
    seen = todo = 1
    while todo:
        b = todo & -todo
        todo ^= b
        new = A[b.bit_length()-1] & ~seen
        todo |= new
        seen |= new
    return seen == full

# Independent direct path count for the base graph and the two extrema.
def direct(A):
    def extend(u, allowed, length):
        choices = A[u] & allowed
        if length == 5:
            return choices.bit_count()
        later = allowed & ~(A[u] | (1 << u))
        z = 0
        while choices:
            b = choices & -choices
            choices ^= b
            z += extend(b.bit_length()-1, later, length+1)
        return z
    z = sum(extend(u, full ^ (1 << u), 1) for u in range(n))
    assert z % 2 == 0
    return z // 2

for m in sorted({0, int(counts.argmin()), int(counts.argmax())}):
    U,A = graph(m)
    z = direct(A)
    assert z == counts[m]
    print("checked mask, shore size, induced P6 six-sets:", m, U.bit_count(), z)

i,j,k = np.array(list(combinations(range(n),3)), dtype=np.intp).T
categories = Counter()
by_size = {}
survivors = []
for m,z in enumerate(counts.tolist()):
    U,A = graph(m)
    con = connected(A)
    closed = np.array([a | (1 << u) for u,a in enumerate(A)], dtype=np.int64)
    dom = bool(np.any((closed[i] | closed[j] | closed[k]) == full))
    categories[con,dom,z == 0] += 1
    if con and not dom and z == 0:
        survivors.append(m)
    size = min(U.bit_count(), n-U.bit_count())
    by_size.setdefault(size, []).append(z)

print("categories (connected, has dominating triple, P6-free):", sorted(categories.items()))
print("smaller shore size: (number of masks, minimum P6 count)")
print({s:(len(a),min(a)) for s,a in sorted(by_size.items())})
print("global min / multiplicity:", int(counts.min()), int(np.sum(counts == counts.min())))
print("global max / multiplicity:", int(counts.max()), int(np.sum(counts == counts.max())))
print("survivor count, first 50 masks:", len(survivors), survivors[:50])
```
