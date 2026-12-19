```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

# Octahedron K_{2,2,2}; opposite pairs are (0,1), (2,3), (4,5).
V = tuple(range(6))
E = tuple((u, v) for u, v in combinations(V, 2) if u // 2 != v // 2)
ei = {e: i for i, e in enumerate(E)}
shape = (4,) * 12
N = 4**12
place = [4**(11-i) for i in range(12)]
print("Edge order:", E)

# A simple cycle either uses one complete path pair (length 9), or
# projects to a simple core cycle and chooses one path on each edge.
eligible = np.ones(shape, dtype=bool)
cycle_counts = {}
for h in range(3, 7):
    P = np.indices((4,) * h, dtype=np.int16) + 1
    even, odd = np.zeros_like(P[0]), np.full_like(P[0], 100)
    for p in P:
        x, y = 2*p, 9-2*p
        even, odd = np.minimum(even+x, odd+y), np.minimum(odd+x, even+y)
    good = odd >= 9
    count = 0
    for S in combinations(V, h):
        for tail in permutations(S[1:]):
            if tail[0] > tail[-1]:
                continue
            c = (S[0],) + tail
            edges = [tuple(sorted((c[i-1], c[i]))) for i in range(h)]
            if all(e in ei for e in edges):
                axes = {ei[e] for e in edges}
                eligible &= good.reshape(tuple(4 if i in axes else 1 for i in range(12)))
                count += 1
    cycle_counts[h] = count
    print("Core cycle length", h, "cycles", count, "labeled profiles remaining",
          np.count_nonzero(eligible), flush=True)

# Exact integral subcase of the 64-mask LP: the seven colors each have
# mass one, with their terminal masks induced by six 3-subsets of [7].
triples = [sum(1 << i for i in S) for S in combinations(range(7), 3)]
D = np.array([[3-(a & b).bit_count() for b in triples] for a in triples],
             dtype=np.int32)
adj = D == 3
reach = np.eye(35, dtype=bool)
reachable = []
for length in range(1, 9):
    reach = reach @ adj
    reachable.append(reach.copy())
for p in range(1, 5):
    assert np.array_equal(reachable[2*p-1] & reachable[(9-2*p)-1],
                          (p-1 <= D) & (D <= p))

# Modulo palette permutations the first triple is fixed and only its
# intersection size with the second triple matters. Enumerate the other four.
free = [np.arange(35).reshape(tuple(35 if i == j else 1 for i in range(4)))
        for j in range(4)]
seed = np.zeros(N, dtype=bool)
for r in range(4):
    second = ((1 << r)-1) | (((1 << (3-r))-1) << 3)
    t = [triples.index(7), triples.index(second)] + free
    codes = np.zeros((35,)*4, dtype=np.int32)
    for i, (u, v) in enumerate(E):
        codes += D[t[u], t[v]] * place[i]
    seed[codes.ravel()] = True
del codes
print("Distinct exact integral edge-distance vectors:", np.count_nonzero(seed))
covered = seed.reshape(shape)
# Convert distance vectors d to profile digits p-1: independently keep
# d or lower it by one. Copy the source to avoid cascading within an axis.
for i in range(12):
    sl = [slice(None)]*12
    sl[i] = slice(1, 4)
    src = covered[tuple(sl)].copy()
    sl[i] = slice(0, 3)
    covered[tuple(sl)] |= src
del src

# Canonicalize eligible profiles under all 48 terminal automorphisms.
# Two 6-digit lookup tables give each permuted base-four profile code.
lut = []
part = np.arange(4096, dtype=np.int32)
for s in permutations(V):
    perm_edges = [tuple(sorted((s[u], s[v]))) for u, v in E]
    if not all(e in ei for e in perm_edges):
        continue
    dest = [place[ei[e]] for e in perm_edges]
    halves = [sum(((part >> (2*(5-j))) & 3) * dest[b+j] for j in range(6))
              for b in (0, 6)]
    lut.append(halves)
assert len(lut) == 48
ef, cf = eligible.ravel(), covered.ravel()
blocks = []
for start in range(0, N, 1 << 18):
    ids = np.flatnonzero(ef[start:start+(1 << 18)]).astype(np.int32) + start
    for hi, lo in lut:
        ids = ids[ids <= hi[ids >> 12] + lo[ids & 4095]]
    blocks.append(ids)
reps = np.concatenate(blocks)
miss = reps[~cf[reps]]
def labels(z):
    return tuple(1+(int(z)//w)%4 for w in place)
print("Eligible labeled:", np.count_nonzero(ef),
      "without integral certificate:", np.count_nonzero(ef & ~cf))
print("Eligible orbits:", len(reps), "integrally certified:", len(reps)-len(miss),
      "requiring rational LP:", len(miss))
n_direct = sum(((reps // w) % 4 == 3).astype(np.int8) for w in place)
print("Eligible orbit counts by number of length-one paths:",
      sorted(Counter(map(int, n_direct)).items()))
if len(miss):
    print("First unresolved orbit representatives (p labels):",
          [labels(z) for z in miss[:20]])
```
