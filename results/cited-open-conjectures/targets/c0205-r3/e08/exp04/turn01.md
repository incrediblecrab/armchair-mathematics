```python
from itertools import combinations
from functools import lru_cache
import numpy as np
import networkx as nx

# Base labels A_i=i, B_i=4+i; lifted vertex (v,j)=2*v+j.
def head(v, j):
    x = 2*v+j
    return 2-x if x in (0, 2) else x

path = [3, 4, 0, 5, 1, 6, 2, 7]
path_arcs = [(max(u, v), min(u, v)) for u, v in zip(path, path[1:])]
internal = [(o+i, o+j) for o in (0, 4) for i in range(4) for j in range(4)
            if i != j and not (i < 3 and j == (i+1) % 3)]
free = sorted((set(internal) | {(i, i+4) for i in range(3)}) - {(1, 0)})
heavy = [(2*u+j, head(v, j)) for u, v in path_arcs for j in (0, 1)]
fixed = heavy + [(2+j, head(0, j ^ 1)) for j in (0, 1)]
assert len(free) == 20 and len(set(fixed)) == 16

# For each shore, tabulate its incident free base-arc IDs by sheet,
# and its incident fixed lifted-arc IDs individually.
tail = np.zeros((16, 3), dtype=np.uint32)
dest = np.zeros_like(tail)
for i, (u, v) in enumerate(free):
    for j in (0, 1):
        tail[2*u+j, j] |= 1 << i
        dest[head(v, j), j] |= 1 << i
for i, (u, v) in enumerate(fixed):
    tail[u, 2] |= 1 << i
    dest[v, 2] |= 1 << i

def shore_table(single):
    a = np.zeros((3, 65536), dtype=np.uint32)
    for v in range(16):
        n = 1 << v
        a[:, n:2*n] = a[:, :n] | single[v, :, None]
    return a

T, H = shore_table(tail), shore_table(dest)
V = 65535
deletions = [sum(1 << v for v in s) for k in range(3)
             for s in combinations(range(16), k)]
assert len(deletions) == 137
subsets = np.arange(65536, dtype=np.uint32)
chunks = []
partitions = 0
for S in deletions:
    U = subsets[(subsets & S) == 0][1:-1]
    W = (V ^ S) ^ U
    partitions += len(U)
    f = T[2, U] & H[2, W]
    # Keep zero fixed crossings or exactly one fixed crossing that is heavy.
    keep = ((f & (f - np.uint32(1))) == 0) & (f < (1 << 14))
    U, W, f = U[keep], W[keep], f[keep]
    t0, t1, h0, h1 = T[0, U], T[1, U], H[0, W], H[1, W]
    bad0 = (t0 & h0) | (t1 & h1)
    bad1 = (t0 & h1) | (t1 & h0)
    # No free arc may cross. A bit in bad0 forces sign 1; bad1 forces 0.
    keep = (bad0 & bad1) == 0
    chunks.append((f[keep].astype(np.uint64) << 40)
                  | (bad1[keep].astype(np.uint64) << 20)
                  | bad0[keep].astype(np.uint64))
assert partitions == sum((1 << (16-S.bit_count())) - 2 for S in deletions)
cubes = np.unique(np.concatenate(chunks))
print("ordered partitions, feasible partitions, distinct cut constraints:",
      partitions, sum(map(len, chunks)), len(cubes), flush=True)

# Exact union of sign subcubes, split into high and low ten-bit blocks.
L = 1023
ALL = (1 << 1024) - 1
pat = [sum(1 << x for x in range(1024) if x & (1 << i)) for i in range(10)]

@lru_cache(None)
def lowset(one, zero):
    z = one | zero
    if not z:
        return ALL
    b = z & -z
    p = pat[b.bit_length()-1]
    return lowset(one & ~b, zero & ~b) & (p if one & b else ALL ^ p)

groups = [{} for _ in range(15)]
for c in map(int, cubes):
    f, zero, one = c >> 40, (c >> 20) & 1048575, c & 1048575
    g = groups[f.bit_length()]
    key = (one >> 10, zero >> 10)
    g[key] = g.get(key, 0) | lowset(one & L, zero & L)

planes = [[0]*1024 for _ in groups]
for plane, g in zip(planes, groups):
    for (one, zero), bits in g.items():
        wild = L ^ (one | zero)
        sub = wild
        while True:
            plane[one | sub] |= bits
            if sub == 0:
                break
            sub = (sub-1) & wild

hist = [0]*15
first = [None]*15
for hi in range(1024):
    bins = [ALL ^ planes[0][hi]]
    for plane in planes[1:]:
        c = plane[hi]
        bins.append(0)
        for k in range(len(bins)-1, 0, -1):
            bins[k] = (bins[k] & ~c) | (bins[k-1] & c)
        bins[0] &= ~c
    for k, b in enumerate(bins):
        hist[k] += b.bit_count()
        if b and first[k] is None:
            first[k] = (hi << 10) | ((b & -b).bit_length()-1)
assert sum(hist) + sum(b.bit_count() for b in planes[0]) == 1 << 20
print("strong:", sum(hist), "not strong:", (1 << 20)-sum(hist))
print("histogram 0..14:", hist, "least attaining masks:", first)
print("free arcs in LSB-first order:", free, flush=True)

def graph(mask):
    arcs = fixed + [(2*u+j, head(v, j ^ ((mask >> i) & 1)))
                    for i, (u, v) in enumerate(free) for j in (0, 1)]
    assert len(set(arcs)) == 56 and all(u != v for u, v in arcs)
    out, inc = [0]*16, [0]*16
    for u, v in arcs:
        out[u] |= 1 << v
        inc[v] |= 1 << u
    assert [(a.bit_count(), b.bit_count()) for a, b in zip(out, inc)] == (
        [(3, 4)]*8 + [(4, 3)]*8)
    assert set(heavy) == {(u, v) for u, v in arcs
                          if out[u].bit_count() > 3 and inc[v].bit_count() > 3}
    return arcs, out, inc

def reach(rows, root, live):
    todo = seen = 1 << root
    while todo:
        b = todo & -todo
        new = rows[b.bit_length()-1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def members(bits):
    return [v for v in range(16) if bits & (1 << v)]

def direct(mask):
    arcs, out, inc = graph(mask)
    good = 0
    for S in deletions:
        live = V ^ S
        root = (live & -live).bit_length()-1
        good += reach(out, root, live) == live and reach(inc, root, live) == live
    hi, lo = divmod(mask, 1024)
    assert (good != 137) == bool((planes[0][hi] >> lo) & 1)
    cuts = {}
    if good == 137:
        for i, (u, v) in enumerate(heavy):
            out[u] ^= 1 << v
            for S in deletions:
                if S & ((1 << u) | (1 << v)):
                    continue
                U = reach(out, u, V ^ S)
                if not U & (1 << v):
                    W = V ^ (S | U)
                    assert [(x, y) for x, y in arcs if U >> x & 1 and W >> y & 1] == [(u, v)]
                    cuts[u, v] = (members(S), members(U))
                    break
            out[u] ^= 1 << v
            assert ((u, v) in cuts) == bool((planes[i+1][hi] >> lo) & 1)
    return good, cuts

best = max(i for i, count in enumerate(hist) if count)
mask = first[best]
for m in set(x for x in first if x is not None) | {0, 1048575, 0x55555, 0xAAAAA}:
    direct(m)
good, cuts = direct(mask)
arcs, out, inc = graph(mask)
print("best mask:", mask, "outgoing row masks:", out, "strong deletion checks:", good)
print("critical heavy arcs with (S, reachable tail shore U):", cuts)
rem = next((e for e in heavy if e not in cuts), None)
if rem is not None:
    G = nx.DiGraph()
    G.add_nodes_from(range(16))
    G.add_edges_from(e for e in arcs if e != rem)
    paths = list(nx.node_disjoint_paths(G, *rem))[:3]
    assert len(paths) == 3 and len(set().union(*(set(p[1:-1]) for p in paths))) == sum(len(p)-2 for p in paths)
    print("removable arc and three bypasses:", rem, paths)
```
