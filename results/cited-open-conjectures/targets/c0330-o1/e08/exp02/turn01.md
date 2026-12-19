```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
import networkx as nx
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b

def edge(i, j):
    i, j = min(i, j), max(i, j)
    return 1 << (j * (j - 1) // 2 + i)

E = [(i, j) for j in range(8) for i in range(j)]
FULL = (1 << 28) - 1
old = [sum(edge(i, j) for i, j in g.edges())
       for g in nx.graph_atlas_g() if len(g) == 7]
assert len(old) == 1044

# Index every labelled seven-vertex graph, retaining an inverse relabelling.
perms = list(permutations(range(7)))
pi = {p: i for i, p in enumerate(perms)}
inverse = np.array([pi[tuple(sorted(range(7), key=p.__getitem__))]
                    for p in perms], dtype=np.int16)
P = np.array(perms, dtype=np.int32)
sm = np.zeros((len(P), 128), dtype=np.uint8)
for m in range(1, 128):
    b = m & -m
    sm[:, m] = sm[:, m-b] | (1 << P[:, b.bit_length()-1])
ep = []
for i, j in E[:21]:
    lo, hi = np.minimum(P[:, i], P[:, j]), np.maximum(P[:, i], P[:, j])
    ep.append(1 << (hi * (hi-1) // 2 + lo))
label = np.full(1 << 21, -1, dtype=np.int16)
back = np.empty_like(label)
orbit = []
for a, w in enumerate(old):
    images = np.zeros(len(P), dtype=np.int32)
    for k in bits(w):
        images |= ep[k]
    label[images], back[images] = a, inverse
    orbit.append(sm[images == w].min(axis=0))
assert label.min() == 0

def rooted(w):
    g = w & ((1 << 21)-1)
    a = int(label[g])
    return 128*a + int(orbit[a][sm[back[g], w >> 21]])

# Extend by vertex 7, then identify the eight possible choices of root.
swaps = [[(edge(r, j), edge(7, j)) for j in range(7) if j != r]
         for r in range(7)] + [[]]
index = [-1] * (128 * len(old))
reps = []
for a, w7 in enumerate(old):
    for m in range(128):
        if orbit[a][m] != m or index[128*a+m] != -1:
            continue
        w = w7 | (m << 21)
        ix = len(reps)
        reps.append(w)
        for swap in swaps:
            z = w
            for b, c in swap:
                if bool(w & b) != bool(w & c):
                    z ^= b | c
            key = rooted(z)
            assert index[key] in (-1, ix)
            index[key] = ix
assert len(reps) == 12346

def adj(w):
    A = [0]*8
    for k in bits(w):
        i, j = E[k]
        A[i] |= 1 << j
        A[j] |= 1 << i
    return A

inside = [sum(1 << k for k, (i, j) in enumerate(E)
              if u & (1 << i) and u & (1 << j)) for u in range(256)]
disjoint = [inside[255 ^ (1 << i) ^ (1 << j)] for i, j in E]

@lru_cache(None)
def traits(h):
    A = adj(h)
    longest = 1
    def walk(v, left, length):
        nonlocal longest
        longest = max(longest, length)
        q = A[v] & left
        while q and longest < 5:
            b = q & -q
            q -= b
            walk(b.bit_length()-1, left ^ b, length+1)
    for v in range(8):
        if A[v] and longest < 5:
            walk(v, 255 ^ (1 << v), 1)
    return longest, any(h & disjoint[k] for k in bits(h))

# P5[M] consists of one nontrivial path and isolates, two disjoint
# edges, or just isolates. Extra edges among its images are allowed.
spec = []
for m in range(32):
    runs = [len(z) for z in bin(m)[2:].split("0") if z]
    spec.append((m.bit_count(), max(runs, default=0), sum(r >= 2 for r in runs) == 2))
pathbits = {(n, l, d): sum(1 << m for m, (size, length, two) in enumerate(spec)
                           if size <= n and length <= l and (not two or d))
            for n in range(9) for l in range(1, 6) for d in (False, True)}

def table(w):
    A = adj(w)
    result = 0
    def cliques(i, later, common):
        nonlocal result
        l, d = traits(w & inside[common])
        result |= pathbits[common.bit_count(), l, d] << (32*i)
        if i < 6:
            while later:
                b = later & -later
                later -= b
                N = A[b.bit_length()-1]
                cliques(i+1, later & N, common & N)
    cliques(0, 255, 255)
    return result

tables = [table(w) for w in reps]
values = sorted(set(tables))
tid = {v: i for i, v in enumerate(values)}
types = [tid[v] for v in tables]
# Bit 32*i+M pairs with bit 223-(32*i+M) in the opposite factor.
dual = [int(f"{v:0224b}"[::-1], 2) for v in values]

groups = {}
profile_ids, profiles = {}, []
edge_hist = Counter()
for ix, w in enumerate(reps):
    e = w.bit_count()
    if e > 18 or any(N.bit_count() == 7 for N in adj(w)):
        continue
    edge_hist[e] += 1
    repairs = Counter()
    for k in bits(FULL ^ w):
        j = index[rooted(w | (1 << k))]
        assert j >= 0
        repairs[types[j]] += 1
    prof = tuple(sorted(repairs.items()))
    if prof not in profile_ids:
        profile_ids[prof] = len(profiles)
        profiles.append(prof)
    key = (e, types[ix], profile_ids[prof])
    if key not in groups:
        groups[key] = [0, w]
    groups[key][0] += 1

@lru_cache(None)
def failed(prof, opposite):
    return sum(count for t, count in profiles[prof] if not (values[t] & dual[opposite]))

classes = sorted((*k, *v) for k, v in groups.items())
# Columns: all unordered pairs, target-free, free with some repair,
# saturated, fewest failed repairs among free pairs.
rows = [[0, 0, 0, 0, None] for _ in range(19)]
best = 57
for ix, (e, t, p, count, w) in enumerate(classes):
    if 2*e > 18:
        break
    for j in range(ix, len(classes)):
        f, u, q, count2, z = classes[j]
        h = e+f
        if h > 18:
            break
        mult = count*(count+1)//2 if j == ix else count*count2
        row = rows[h]
        row[0] += mult
        if values[t] & dual[u]:
            continue
        failures = failed(p, u) + failed(q, t)
        row[1] += mult
        row[2] += mult * (failures < 56-h)
        row[3] += mult * (failures == 0)
        row[4] = failures if row[4] is None else min(row[4], failures)
        if failures < best:
            best, example = failures, (w, z)
for h, row in enumerate(rows):
    assert row[0] == sum((a*(a+1)//2 if e == f else a*b)
                         for e, a in edge_hist.items() for f, b in edge_hist.items()
                         if e <= f and e+f == h)
print("8-vertex classes:", len(reps), "eligible factors:", sum(edge_hist.values()))
print("internal_edges  pairs  free  free_with_some_repair  saturated  min_failed")
for h, row in enumerate(rows):
    print(h, *row)
print("totals:", *(sum(r[c] for r in rows) for c in range(4)))

# Independently verify the closest pair on the actual 16-vertex host,
# without using factor tables, for the original and every missing edge.
six = [(C, sum(1 << v for v in C)) for C in combinations(range(16), 6)]
def direct(w, z):
    A = [N | (255 << 8) for N in adj(w)] + [(N << 8) | 255 for N in adj(z)]
    def path(seq, left):
        if len(seq) == 5:
            return seq
        for v in bits(A[seq[-1]] & left):
            out = path(seq + (v,), left ^ (1 << v))
            if out:
                return out
    for C, mask in six:
        if any(mask & ~(A[v] | (1 << v)) for v in C):
            continue
        common = 65535
        for v in C:
            common &= A[v]
        if common.bit_count() >= 5:
            for v in bits(common):
                out = path((v,), common ^ (1 << v))
                if out:
                    return C, out

w, z = example
assert direct(w, z) is None
misses, certificates = [], {}
for side, g in enumerate(example):
    for k in bits(FULL ^ g):
        W, Z = (w | (1 << k), z) if side == 0 else (w, z | (1 << k))
        witness = direct(W, Z)
        missing = tuple(v + 8*side for v in E[k])
        if witness is None:
            misses.append(missing)
        else:
            certificates[missing] = witness
assert len(misses) == best
print("closest X,Y (local labels 0..7):", [[E[k] for k in bits(g)] for g in example])
print("host edges:", 64+w.bit_count()+z.bit_count(), "successful repairs:", len(certificates),
      "failed repairs:", len(misses), "failed edges (global labels):", misses)
if not misses:
    print("repair witnesses (six centers, five path vertices in order):", certificates)
```
