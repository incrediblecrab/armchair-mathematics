```python
import os, pickle, shutil, tempfile, time
from itertools import combinations, permutations
from collections import Counter

start = time.monotonic()
work = tempfile.mkdtemp(prefix="fourport-")
print("Workspace:", work, flush=True)
print("Native tools:", {x: shutil.which(x) for x in ("c++", "g++", "clang++")}, flush=True)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def relabel(g, order):
    pos = [0] * len(g)
    for i, v in enumerate(order):
        pos[v] = i
    return tuple(sum(1 << pos[w] for w in bits(g[v])) for v in order)

def bfs_encodings(g):
    # Every possible BFS discovery order, including all tie breaks.
    n = len(g)
    def extend(order, used, i):
        if len(order) == n:
            yield relabel(g, order)
            return
        new = g[order[i]] & ~used
        for seq in permutations(bits(new)):
            yield from extend(order + seq, used | new, i + 1)
    for r in range(n):
        yield from extend((r,), 1 << r, 0)

def cubic_parents(n):
    # In discovery order, forward neighbours are previously discovered
    # vertices with spare degree, followed by consecutive new labels.
    g = [0] * n
    seen = set()
    def fill(i, k):
        if i == k:
            if k == n:
                a = tuple(g)
                if a not in seen:
                    seen.update(bfs_encodings(a))
                    yield a
            return
        need = 3 - g[i].bit_count()
        avail = [j for j in range(i + 1, k) if g[j].bit_count() < 3]
        for t in range(max(0, need - (n - k)), min(len(avail), need) + 1):
            end = k + need - t
            for old in combinations(avail, t):
                ns = old + tuple(range(k, end))
                mask = sum(1 << j for j in ns)
                g[i] ^= mask
                for j in ns:
                    g[j] ^= 1 << i
                yield from fill(i + 1, end)
                for j in ns:
                    g[j] ^= 1 << i
                g[i] ^= mask
    return list(fill(0, 1))

def connected(g):
    used = fringe = 1
    while fringe:
        nb = 0
        for i in bits(fringe):
            nb |= g[i]
        fringe = nb & ~used
        used |= fringe
    return used.bit_count() == len(g)

def canon_fragment(g):
    # Canonical adjacency in a labelling whose first four vertices are ports.
    ports = sum(1 << i for i, row in enumerate(g) if row.bit_count() == 2)
    assert ports.bit_count() == 4
    def search(part):
        while True:
            out = []
            for cell in part:
                if cell & (cell - 1) == 0:
                    out.append(cell)
                    continue
                groups = {}
                for v in bits(cell):
                    sig = tuple((g[v] & c).bit_count() for c in part)
                    groups[sig] = groups.get(sig, 0) | (1 << v)
                out.extend(groups[s] for s in sorted(groups))
            if len(out) == len(part):
                break
            part = out
        if len(part) == len(g):
            return relabel(g, [c.bit_length() - 1 for c in part])
        _, j = min((c.bit_count(), j) for j, c in enumerate(part) if c & (c - 1))
        cell = part[j]
        prev, best = [], None
        for v in bits(cell):
            if any((g[v] ^ g[w]) & ~((1 << v) | (1 << w)) == 0 for w in prev):
                continue
            prev.append(v)
            b = 1 << v
            val = search(part[:j] + [b, cell ^ b] + part[j+1:])
            if best is None or val < best:
                best = val
        return best
    return search([ports, ((1 << len(g)) - 1) ^ ports] if len(g) > 4 else [ports])

parents = {}
for n, expected in ((4,1), (6,2), (8,5), (10,19), (12,85)):
    parents[n] = cubic_parents(n)
    assert len(parents[n]) == expected, (n, len(parents[n]))
# Fano incidence graph: point i is incident with lines i, i+1, i+3 mod 7.
h = [0] * 14
for i in range(7):
    for d in (0, 1, 3):
        j = 7 + (i+d) % 7
        h[i] |= 1 << j
        h[j] |= 1 << i
parents[14] = [tuple(h)]

fragments = []
for n, graphs in parents.items():
    types, counts = set(), Counter()
    for g in graphs:
        edges = [(i,j) for i in range(n) for j in bits(g[i]) if j > i]
        for (u,v), (w,x) in combinations(edges, 2):
            if len({u,v,w,x}) != 4:
                continue
            counts["cuts"] += 1
            f = list(g)
            for a,b in ((u,v),(w,x)):
                f[a] ^= 1 << b
                f[b] ^= 1 << a
            if connected(f):
                counts["connected"] += 1
                types.add(canon_fragment(f))
    fragments.extend(sorted(types))
    print("order", n, "parents", len(graphs), "cuts", counts["cuts"],
          "connected cuts", counts["connected"], "unoriented types", len(types),
          "elapsed", round(time.monotonic()-start, 1), flush=True)

assert all([row.bit_count() for row in f] == [2]*4 + [3]*(len(f)-4)
           for f in fragments)
with open(os.path.join(work, "census.pkl"), "wb") as out:
    pickle.dump((parents, fragments), out)
print("Saved", len(fragments), "connected fragment types; all 24 port orders retained implicitly.")
```
