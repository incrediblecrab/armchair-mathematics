```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import defaultdict, Counter
from functools import lru_cache
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def packed(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def local(A, S):
    return sum(((A[i] >> j) & 1) << h
               for h, (i, j) in enumerate(combinations(S, 2)))

# Delete the last one or two labels from every labeled P6. The tables
# specify precisely which traces put that path back. In the two-label
# table we need only adjacent new vertices, since it is a move table.
def templates(n):
    D = defaultdict(set)
    for p in permutations(range(6)):
        if p[0] > p[-1]:
            continue
        A = [0] * 6
        for i, j in zip(p, p[1:]):
            A[i] |= 1 << j
            A[j] |= 1 << i
        h = local(A, range(n))
        mask = (1 << n) - 1
        if n == 5:
            D[h].add(A[5] & mask)
        elif A[4] & (1 << 5):
            D[h, A[4] & mask].add(A[5] & mask)
    return D

one = {}
for h, bad in templates(5).items():
    one[h] = np.array([i not in bad for i in range(32)], dtype=bool)
two = defaultdict(dict)
for (h, i), bad in templates(4).items():
    two[h][i] = tuple(sorted(bad))

U = np.arange(4096, dtype=np.uint16)
def projections(k):
    out = []
    for S in combinations(range(12), k):
        a = np.zeros(4096, dtype=np.uint8)
        for j, v in enumerate(S):
            a |= (((U >> v) & 1) << j).astype(np.uint8)
        out.append((S, a))
    return out

proj4, proj5 = projections(4), projections(5)

def path_count(A, k):
    def dfs(v, left, forbidden):
        if left == 1:
            return 1
        return sum(dfs(w, left - 1, forbidden | A[v] | (1 << v))
                   for w in bits(A[v] & ~forbidden))
    return sum(dfs(v, k, 0) for v in range(len(A))) // 2

def trace_game(A, ts):
    n = len(ts)
    ext = (1 << n) - 1
    allr = (1 << (n + 6)) - 1
    # Robber labels 0..n-1 are outside traces; n..n+5 are pinned
    # private vertices. A cop always in Q makes Q itself unsafe.
    blocked = [0] * n
    for S, proj in proj4:
        rules = two.get(local(A, S))
        if not rules:
            continue
        codes = proj[ts]
        groups = {}
        for i, bad in rules.items():
            js = np.flatnonzero(codes == i)
            if not len(js):
                continue
            b = 0
            for y in bad:
                if y not in groups:
                    groups[y] = packed(codes == y)
                b |= groups[y]
            if b:
                for j in js.tolist():
                    blocked[j] |= b
    near = [packed(((ts >> i) & 1) != 0) for i in range(12)]
    cover = []
    for i in range(12):
        pin = (A[i] | (1 << i)) >> 6
        cover.append(near[i] | (pin << n))
    adj = [(ext & ~blocked[i]) | (1 << i) | ((int(t) >> 6) << n)
           for i, t in enumerate(ts)]
    adj += cover[6:]

    pairs = list(combinations_with_replacement(range(12), 2))
    ids = {p: i for i, p in enumerate(pairs)}
    mobile = []
    for a, b in pairs:
        mobile.append(sorted({ids[min(x, y), max(x, y)]
                              for x in bits(A[a] | (1 << a))
                              for y in bits(A[b] | (1 << b))}))
    # safe[p][g] is the robber's set immediately before a cops' turn.
    safe = [[allr & ~(cover[a] | cover[b] | cover[g]) for g in range(6)]
            for a, b in pairs]
    hist = []
    while True:
        hist.append(sum(x.bit_count() for row in safe for x in row))
        for i, row in enumerate(safe):
            if 0 in row:
                return "WIN", (row.index(0), *pairs[i]), hist
        @lru_cache(None)
        def pre(mask):
            v = 0
            for r in bits(mask):
                v |= adj[r]
                if v == allr:
                    break
            return v
        common = []
        for row in safe:
            v = allr
            for mask in row:
                v &= pre(mask)
                if not v:
                    break
            common.append(v)
        pre.cache_clear()
        new = []
        for i, opts in enumerate(mobile):
            v = allr
            for j in opts:
                v &= common[j]
                if not v:
                    break
            new.append([s & v for s in safe[i]])
        if new == safe:
            return "ABSTRACT_SURVIVAL", None, hist
        safe = new

cores = []
for atlas_id, G in enumerate(nx.graph_atlas_g()):
    if len(G) != 6:
        continue
    P = [sum(1 << j for j in G[i]) for i in range(6)]
    for S in combinations(range(6), 4):
        m = sum(1 << i for i in S)
        deg = sorted((P[i] & m).bit_count() for i in S)
        if deg in ([1, 1, 2, 2], [1, 1, 1, 1], [0, 1, 1, 2]):
            break
    else:
        A = [(63 ^ (1 << i)) | (1 << (6+i)) for i in range(6)]
        A += [(1 << i) | (P[i] << 6) for i in range(6)]
        cores.append((atlas_id, local(P, range(6)), A))

print("private representatives after exclusions:", len(cores), flush=True)
print("columns: atlas_id private_edge_mask core_P5 core_P6 "
      "nonempty_Q_types empty_Q_types result opening(g,a,b) state_counts", flush=True)
tot = Counter()
for aid, h, A in cores:
    p5, p6 = path_count(A, 5), path_count(A, 6)
    if p6:
        tot["invalid core"] += 1
        print(aid, h, p5, p6, "invalid core", flush=True)
        continue
    ok = np.ones(4096, dtype=bool)
    for S, proj in proj5:
        good = one.get(local(A, S))
        if good is not None:
            ok &= good[proj]
    ts = U[ok & ((U & 63) != 0)]
    extra = int(np.count_nonzero(ok & ((U & 63) == 0)))
    outcome, opening, hist = trace_game(A, ts)
    tot[outcome] += 1
    print(aid, h, p5, p6, len(ts), extra, outcome, opening, hist, flush=True)
print("TOTAL", dict(tot))
```
