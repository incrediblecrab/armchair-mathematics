```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import base64, zlib, struct

V = range(27)
ALL = (1 << 27) - 1
seed = (1, 4, 2)
cross = []
for s in seed:
    optional = [d for d in range(5) if d != s]
    cross.append(tuple((1 << s) | sum(1 << d for b, d in enumerate(optional)
                                       if q >> b & 1) for q in range(16)))

def unsigned(x):
    return min(x % 9, (-x) % 9)

def edge_class(u, v):
    j, i = divmod(u, 9)
    h, k = divmod(v, 9)
    d = unsigned(i-k)
    if j == h:
        assert d
        return 1 << (4*j + d-1)
    source = j if (j+1) % 3 == h else h
    return 1 << (12 + 5*source + d)

E = [[edge_class(u, v) if u != v else 0 for v in V] for u in V]
def intrabit(j, d):
    return 0 if d == 0 else 1 << (4*j+d-1)

def graph(mask):
    return tuple(sum(1 << v for v, bit in enumerate(row) if mask & bit) for row in E)

def signature(path):
    assert len(path) == len(set(path)) == 6
    need = forbid = 0
    for i, u in enumerate(path):
        for h in range(i):
            if h == i-1:
                need |= E[u][path[h]]
            else:
                forbid |= E[u][path[h]]
    assert not (need & forbid)
    return need, need | forbid

def matches(mask, sig):
    need, tested = sig
    return mask & tested == need

def find_path(A, starts):
    # free contains unused vertices nonadjacent to every vertex BEFORE tip.
    path = []
    def extend(tip, free):
        path.append(tip)
        if len(path) == 6:
            return tuple(path)
        options = free & A[tip]
        newfree = free & ~A[tip] & ~(1 << tip)
        while options:
            bit = options & -options
            options ^= bit
            answer = extend(bit.bit_length()-1, newfree)
            if answer is not None:
                return answer
        path.pop()
    # Simultaneous translation in Z9 puts any first endpoint at coordinate 0.
    for u in starts:
        answer = extend(u, ALL ^ (1 << u))
        if answer is not None:
            return answer

def find_or_reuse(mask, A, starts, cache):
    if any(matches(mask, w) for w in cache):
        return True
    path = find_path(A, starts)
    if path is None:
        return False
    w = signature(path)
    assert matches(mask, w)
    cache.append(w)
    return True

seedmask = sum(1 << (12 + 5*j + s) for j, s in enumerate(seed))
assert matches(seedmask, signature((0, 10, 2, 12, 4, 14)))
assert all(row.bit_count() == 4 for row in graph(seedmask))

single = {(j, d): signature(tuple(9*j + t*d % 9 for t in range(6)))
          for j in range(3) for d in (1, 2, 4)}
pairbad = {}
paircaches = [[], [], []]
for j in range(3):
    h = (j+1) % 3
    for a, b, q in product((0, 3), (0, 3), range(16)):
        m = intrabit(j, a) | intrabit(h, b) | (cross[j][q] << (12+5*j))
        pairbad[j, a, b, q] = find_or_reuse(m, graph(m), (9*j, 9*h), paircaches[j])

def domination(A):
    B = tuple(row | (1 << u) for u, row in enumerate(A))
    # Translate one member of a minimum dominating set to coordinate 0.
    anchors = (0, 9, 18)
    for u in anchors:
        if B[u] == ALL:
            return (u,)
    for u in anchors:
        for v in V:
            if B[u] | B[v] == ALL:
                return (u, v)
    for u in anchors:
        for v, w in combinations(V, 2):
            if B[u] | B[v] | B[w] == ALL:
                return (u, v, w)
    return ()

counts = Counter()
fullcache = []
pending = []
edges_free = Counter()
for ds in product(range(5), repeat=3):
    internal = sum(intrabit(j, d) for j, d in enumerate(ds))
    if any((j, d) in single and matches(internal, single[j, d])
           for j, d in enumerate(ds)):
        counts["P6_one_layer"] += 4096
        continue
    for qs in product(range(16), repeat=3):
        if any(pairbad[j, ds[j], ds[(j+1) % 3], qs[j]] for j in range(3)):
            counts["P6_two_layers"] += 1
            continue
        m = internal | sum(cross[j][q] << (12+5*j) for j, q in enumerate(qs))
        if any(matches(m, w) for w in fullcache):
            counts["P6_three_layers"] += 1
            continue
        A = graph(m)
        path = find_path(A, (0, 9, 18))
        if path is not None:
            w = signature(path)
            assert matches(m, w)
            fullcache.append(w)
            counts["P6_three_layers"] += 1
            continue
        edges_free[sum(row.bit_count() for row in A)//2] += 1
        D = domination(A)
        if D:
            counts[f"domination_{len(D)}"] += 1
        else:
            counts["need_game"] += 1
            a, b, c = ds
            x, y, z = qs
            pending.append((25*a+5*b+c)*4096 + 256*x+16*y+z)

assert sum(counts.values()) == 512000
print("Raw labeled masks, disjoint first-rejection counts:", dict(counts))
print("P6-free masks by number of edges:", sorted(edges_free.items()))
print("Distinct cached signatures (one, two by pair, three):",
      len(single), [len(c) for c in paircaches], len(fullcache))
print("Masks needing the unrestricted three-cop game:", len(pending))
if len(pending) <= 100:
    print("IDs:", pending)
else:
    print("IDs, zlib/base85 little-endian uint32:",
          base64.b85encode(zlib.compress(b"".join(struct.pack("<I", n)
                                                  for n in pending), 9)).decode())
```
