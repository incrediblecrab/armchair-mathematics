```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

V = tuple(range(15))
C = set(range(6))
B = {1: (6, 7), 2: (8, 9), 3: (10, 11)}
u = {1: 12, 2: 13, 3: 14}
pairs = list(combinations(V, 2))
idx = {p: j for j, p in enumerate(pairs)}

def edge(x, y):
    return 1 << idx[tuple(sorted((x, y)))]

def clique(S):
    return sum(edge(x, y) for x, y in combinations(sorted(S), 2))

base = clique(C)
paths = {}
for i in (1, 2, 3):
    outside = B[i] + tuple(u[j] for j in u if j != i)
    center = C - {0, i}
    base |= sum(edge(x, y) for x in center for y in outside)
    paths[i] = [
        sum(edge(x, y) for x, y in zip(p, p[1:]))
        for p in permutations((0, i) + outside)
        if p.index(i) == p.index(0) + 1
    ]
    assert len(set(paths[i])) == len(paths[i]) == 120

# The three deletions are distinct mandatory edges for every path triple.
# Apply the size cutoff before expanding the four choices of third deletion.
raw_sizes = Counter()
unions = set()
for p in paths[1]:
    for q in paths[2]:
        pq = base | p | q
        for r in paths[3]:
            g = pq | r
            size = g.bit_count() - 3
            raw_sizes[size] += 1
            if size <= 59:
                unions.add(g)

deletions = {
    c: edge(4, 6) | edge(5, 8) | edge(c, 10)
    for c in sorted(C - {0, 3})
}
hosts = sorted({g & ~d for g in unions for d in deletions.values()})
assert sum(raw_sizes.values()) == 120**3
assert len(hosts) == 4 * len(unions)
print("Path triples by final edge count, per choice of c:", sorted(raw_sizes.items()))
print("Distinct labeled hosts retained:", len(hosts), flush=True)

# Bit j denotes host j. Each AND below requires incidences in the SAME
# host. This batches exact, non-induced subgraph tests for each added edge.
H = len(hosts)
full = (1 << H) - 1
raw = np.frombuffer(b"".join(g.to_bytes(14, "little") for g in hosts),
                    dtype=np.uint8).reshape(H, 14)
bits = np.unpackbits(raw, axis=1, bitorder="little")[:, :len(pairs)]
packed = np.packbits(bits, axis=0, bitorder="little")
A = [[0] * 15 for _ in V]
for j, (x, y) in enumerate(pairs):
    A[x][y] = A[y][x] = int.from_bytes(packed[:, j].tobytes(), "little")

# A B-vertex has at most four center neighbors and two path neighbors,
# even before deletions. One addition cannot give it center degree nine.
centers = []
for Q in combinations(sorted(C | set(u.values())), 4):
    centers.append((Q, tuple(combinations(Q, 2)), tuple(v for v in V if v not in Q)))

def targets(domain):
    found = 0
    for (a, b, c, d), internal, outside in centers:
        eligible = domain & ~found
        if not eligible:
            break
        for x, y in internal:
            eligible &= A[x][y]
        if not eligible:
            continue
        common = {}
        for v in outside:
            m = eligible & A[a][v] & A[b][v] & A[c][v] & A[d][v]
            if m:
                common[v] = m
        if len(common) < 6:
            continue
        # at[t] marks hosts with at least t distinct common neighbors.
        at = [eligible] + [0] * 6
        for j, m in enumerate(common.values(), 1):
            for t in range(min(j, 6), 0, -1):
                at[t] |= at[t - 1] & m
        possible = at[6]
        if not possible:
            continue
        nxt = {
            v: [(w, m) for w in common if v != w and
                (m := possible & common[w] & A[v][w])]
            for v in common
        }
        def extend(v, used, live, length):
            nonlocal found
            if length == 6:
                found |= live
                return
            for w, m in nxt[v]:
                if not (used >> w) & 1:
                    more = live & m & ~found
                    if more:
                        extend(w, used | (1 << w), more, length + 1)
        for v, m in common.items():
            live = possible & m & ~found
            if live:
                extend(v, 1 << v, live, 1)
    return found

original = targets(full)
free = full ^ original
print("Already contain target:", original.bit_count(), "target-free:", free.bit_count(), flush=True)

def unpack(m):
    return np.unpackbits(np.frombuffer(m.to_bytes((H + 7) // 8, "little"),
                                       dtype=np.uint8), bitorder="little")[:H]

failed = {}
nf = np.zeros(H, dtype=np.int16)
for x, y in pairs:
    old = A[x][y]
    domain = free & ~old
    A[x][y] = A[y][x] = full
    bad = domain ^ targets(domain)
    A[x][y] = A[y][x] = old
    failed[x, y] = bad
    nf += unpack(bad)

assert failed[4, 6] == failed[5, 8] == 0
assert all(failed[c, 10] == 0 for c in deletions)
free_rows = unpack(free).astype(bool)
print("Failure histogram on target-free hosts:", sorted(Counter(map(int, nf[free_rows])).items()))
for c in deletions:
    group = ~bits[:, idx[c, 10]].astype(bool)
    vals = nf[group & free_rows]
    print("c =", c, "retained =", int(group.sum()), "free =", len(vals),
          "minimum failures =", int(vals.min()) if len(vals) else None)
special = ((6, 8), (6, 10), (8, 10))
blocked = failed[special[0]] | failed[special[1]] | failed[special[2]]
print("Target-free hosts failing at least one of the three b-pairs:", blocked.bit_count())

# Independent scalar verification for a minimizing example: all K4s,
# including ones touching B, and all simple paths in their common neighborhoods.
def witness(g, k):
    adj = [set() for _ in V]
    for j, (x, y) in enumerate(pairs):
        if (g >> j) & 1:
            adj[x].add(y)
            adj[y].add(x)
    def walk(p, left):
        if len(p) == k:
            return p
        for w in sorted(adj[p[-1]] & left):
            ans = walk(p + (w,), left - {w})
            if ans is not None:
                return ans
    for Q in combinations(V, 4):
        if not all(y in adj[x] for x, y in combinations(Q, 2)):
            continue
        S = set.intersection(*(adj[x] for x in Q))
        if len(S) >= k:
            for v in sorted(S):
                p = walk((v,), S - {v})
                if p is not None:
                    return Q, p

if free:
    best = int(nf[free_rows].min())
    j = int(np.flatnonzero(free_rows & (nf == best))[0])
    g = hosts[j]
    assert witness(g, 6) is None
    longest = next(k for k in range(5, 0, -1) if witness(g, k) is not None)
    repairs = {p: witness(g | edge(*p), 6) for p in pairs if not g & edge(*p)}
    misses = [p for p, w in repairs.items() if w is None]
    assert misses == [p for p in pairs if (failed[p] >> j) & 1]
    print("Best host edges:", [p for p in pairs if g & edge(*p)])
    print("Edge count:", g.bit_count(), "maximum original common-neighborhood path order:", longest)
    print("Failed additions:", misses, "successful additions:", len(repairs) - len(misses))
    if not misses:
        print("Full repair certificate (edge: (center, ordered path)):", repairs)
```
