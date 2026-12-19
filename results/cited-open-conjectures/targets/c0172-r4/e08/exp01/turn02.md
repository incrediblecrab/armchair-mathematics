```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from hashlib import sha256
import numpy as np
import networkx as nx

H = nx.from_graph6_bytes(b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G")
ok, emb = nx.check_planarity(H)
assert ok
seen = set()
F = []
for a in emb:
    for b in emb[a]:
        if (a, b) not in seen:
            face = tuple(sorted(emb.traverse_face(a, b, seen)))
            assert len(face) == 3
            if set(face).isdisjoint({6, 7, 8, 17}):
                F.append(face)
F.sort()
n = len(F)
V = sorted(set().union(*F))
incidence = Counter(edge for f in F for edge in combinations(f, 2))
boundary = [e for e in incidence if incidence[e] == 1]
assert (0, 5) in boundary and len(V) == 14 and n == 21
G = H.copy()
G.remove_node(7)
assert [set(G[v]) for v in (6, 8, 17)] == [
    {0, 5, 15, 16, 17}, {0, 9, 16, 17}, {6, 8, 16}]

pairs, rims = [], []
adj = [[] for _ in F]
for i, j in combinations(range(n), 2):
    A, B = set(F[i]), set(F[j])
    if len(A & B) != 2:
        continue
    a, b = sorted(A & B)
    x, = A - B
    y, = B - A
    e = len(pairs)
    pairs.append((i, j))
    rims.append((a, x, b, y))
    adj[i].append((j, e))
    adj[j].append((i, e))
assert len(pairs) == 29

# Each map is summarized by its 21 singleton and 29 paired-face permissions.
# Pin 0,5 to colors 0,1: their boundary edge survives in every matching
# and is a consecutive pair even when its marked face is replaced.
free = [v for v in V if v not in (0, 5)]
pc = np.array([s.bit_count() for s in range(16)], dtype=np.uint8)
keys, weights = [], []
block = 1 << 17
for start in range(0, 4**len(free), block):
    q = np.arange(start, start + block, dtype=np.uint32)
    c = {v: ((q >> (2*i)) & 3).astype(np.uint8) for i, v in enumerate(free)}
    c[0] = np.zeros(len(q), dtype=np.uint8)
    c[5] = np.ones(len(q), dtype=np.uint8)
    keep = np.ones(len(q), dtype=bool)
    for a, b in boundary:
        keep &= c[a] != c[b]
    # A monochromatic old triangle cannot be rainbow or part of a valid rim.
    for a, b, d in F:
        keep &= (c[a] != c[b]) | (c[b] != c[d])
    c = {v: a[keep] for v, a in c.items()}
    m6 = (1 << c[0]) | (1 << c[5]) | (1 << c[15]) | (1 << c[16])
    m8 = (1 << c[0]) | (1 << c[9]) | (1 << c[16])
    w = np.zeros(len(m6), dtype=np.uint8)
    for t in range(4):  # color of vertex 17
        w += (pc[m6 | (1 << t)] >= 3) & (pc[m8 | (1 << t)] >= 3)
    # N(17) then passes for exactly six ordered choices of colors of 6,8,
    # regardless of t. Restore these choices and the 12 pin choices at the end.
    keep = w != 0
    w = w[keep]
    c = {v: a[keep] for v, a in c.items()}
    key = np.zeros(len(w), dtype=np.uint64)
    for i, (a, b, d) in enumerate(F):
        p = (c[a] != c[b]) & (c[b] != c[d]) & (c[d] != c[a])
        key |= p.astype(np.uint64) << i
    for e, (a, x, b, y) in enumerate(rims):
        p = ((c[a] != c[x]) & (c[x] != c[b]) & (c[b] != c[y])
             & (c[y] != c[a]) & ((c[a] == c[b]) | (c[x] == c[y])))
        key |= p.astype(np.uint64) << (n + e)
    keys.append(key)
    weights.append(w)

key, inv = np.unique(np.concatenate(keys), return_inverse=True)
wt = np.zeros(len(key), dtype=np.int64)
np.add.at(wt, inv, np.concatenate(weights))
del keys, weights, inv
full = (1 << n) - 1
assert int(wt[(key & full) == full].sum()) * 72 == 67968
print("distinct permission records:", len(key), flush=True)

@lru_cache(None)
def branches(S):
    active = [i for i in range(n) if S & (1 << i)]
    opts = {i: [(j, e) for j, e in adj[i] if S & (1 << j)] for i in active}
    isolated = sum(1 << i for i in active if not opts[i])
    if isolated:
        return [(isolated, 0, S ^ isolated)]
    i = min(active, key=lambda a: (len(opts[a]), a))
    T = S ^ (1 << i)
    return ([(1 << i, 0, T)] +
            [(1 << (n + e), 1 << e, T ^ (1 << j)) for j, e in opts[i]])

counts = {}
def search(S, M, k, w):
    if not S:
        counts[M] = 72 * int(w.sum())
        return
    for required, edge, T in branches(S):
        keep = (k & required) == required
        search(T, M | edge, k[keep], w[keep])

search(full, 0, key, wt)
expected = (1, 29, 353, 2353, 9405, 23227, 35254, 31703, 15642, 3651, 284)
assert counts[0] == 67968 and len(counts) == sum(expected)

def diagonals(M):
    return [tuple(rims[e][::2]) for e in range(len(rims)) if M & (1 << e)]

print("size matchings zeros minimum maximum sum_of_labeled_counts")
for s, num in enumerate(expected):
    vals = [v for M, v in counts.items() if M.bit_count() == s]
    assert len(vals) == num
    print(s, num, vals.count(0), min(vals), max(vals), sum(vals))
lo, hi = min(counts.values()), max(counts.values())
for name, val in (("minimum", lo), ("maximum", hi)):
    masks = sorted(M for M, v in counts.items() if v == val)
    print(name, val, "multiplicity", len(masks), "example removed diagonals", diagonals(masks[0]))
print("sha256 of decimal 'mask count\\n' rows, sorted by numerical mask:",
      sha256("".join(f"{M} {counts[M]}\n" for M in sorted(counts)).encode()).hexdigest())
```
