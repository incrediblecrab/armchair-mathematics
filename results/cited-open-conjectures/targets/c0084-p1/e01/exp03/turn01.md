```python
from itertools import product, combinations
from collections import Counter

# Dihedral code k+4f acts on Z/4 by j -> k+(-1)^f j. Code 8 is c.
C = 8
gen = {"a": 4, "b": 5, "c": C}

def dmul(u, v):
    return ((u % 4 + (1 if u < 4 else -1) * (v % 4)) % 4) + ((u ^ v) & 4)

def push(p, g):
    if not g:
        return p
    if not p or (p[-1] == C) != (g == C):
        return p + (g,)
    h = 0 if g == C else dmul(p[-1], g)
    return p[:-1] + ((h,) if h else ())

def reduce_nf(seq):
    p = ()
    for g in seq:
        p = push(p, g)
    return p

def read(s):
    return reduce_nf(gen[ch] for ch in s)

spell = {C: "c"}
for s in ("a", "b", "ab", "ba", "aba", "bab", "abab"):
    g, = read(s)
    spell[g] = s
assert len(spell) == 8 and read("abab") == read("baba") == (2,)

def text(p):
    return "".join(spell[g] for g in p)

V = []
for k in range(4):
    factors = [range(8)] if k == 0 else [range(8)] + [range(1, 8)]*(k-1) + [range(8)]
    for ds in product(*factors):
        p = (ds[0],) if ds[0] else ()
        for d in ds[1:]:
            p += (C,) + ((d,) if d else ())
        V.append(p)
V.sort(key=lambda p: (len(text(p)), text(p)))
idx = {p: i for i, p in enumerate(V)}
word = list(map(text, V))
L = list(map(len, word))
n = len(V)
B = [1 << i for i in range(n)]
M = [i for i, p in enumerate(V) if p and p[-1] == 2]
MB = sum(B[i] for i in M)
assert len(idx) == n == 3656 and len(M) == 457

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

down, up, ideal = ([0]*n for _ in range(3))
for y, s in enumerate(word):
    lower = {idx[read(s[:j] + s[j+1:])] for j in range(len(s))}
    assert len(lower) == L[y] and all(L[x] < L[y] for x in lower)
    ideal[y] = B[y]
    for x in lower:
        down[y] |= B[x]
        up[x] |= B[y]
        ideal[y] |= ideal[x]
adj = [d | u for d, u in zip(down, up)]

# Independent subword-ideal check; -1 denotes a step outside the c bound.
step = {s: [idx.get(push(p, g), -1) for p in V] for s, g in gen.items()}
for w in M:
    sub = {0}
    for s in word[w]:
        sub |= {step[s][v] for v in sub}
        assert -1 not in sub
    assert sum(B[v] for v in sub) == ideal[w]

inv = [tuple(g if g >= 4 else (-g) % 4 for g in reversed(p)) for p in V]
def reflection_difference(y, x):
    p = reduce_nf(V[y] + inv[x])
    while len(p) > 1 and (p[0] == C) == (p[-1] == C):
        p = push(p[1:], p[0])
    return len(p) == 1 and p[0] in (4, 5, 6, 7, C)

for x, y in combinations(M, 2):
    assert reflection_difference(y, x) == bool(up[x] & B[y])

above = {x: 0 for x in M}
cosetmax = []
for z, p in enumerate(V):
    prefix = p[:-1] if p and p[-1] != C else p
    cosetmax.append(idx[prefix + (2,)])
    for x in members(ideal[z] & MB):
        above[x] |= B[z]

stats = [Counter() for _ in range(4)]
hist = Counter()
cases = {}
best = {}
example_positive = None
for w in M:
    I = ideal[w]
    S = stats[word[w].count("c")]
    S["tops"] += 1
    deg = {v: (adj[v] & I).bit_count() for v in members(I)}
    assert deg[w] == L[w] and min(deg.values()) == L[w]
    assert all(deg[cosetmax[v]] == d for v, d in deg.items())
    pos = sum(B[v] for v, d in deg.items() if d > L[w])
    S["tops_with_positive"] += bool(pos)
    S["largest_defect"] = max(S["largest_defect"], max(deg.values()) - L[w])
    starts = I & MB
    S["comparable_max_pairs"] += starts.bit_count()
    S["positive_starts"] += (starts & pos).bit_count()
    if pos and example_positive is None:
        z = next(members(pos & MB))
        example_positive = (word[w], L[w], word[z], deg[z])
    for x in members(starts & ~pos):
        witnesses = above[x] & pos  # Includes every positive z >= x, maximal or not.
        if not witnesses:
            continue
        S["zero_below_positive"] += 1
        eligible = up[x] & I & MB
        before = (up[x] & pos).bit_count()
        after = (eligible & pos).bit_count()
        hist[before, after] += 1
        S["ordinary_misses"] += before == 0
        S["parabolic_misses"] += after == 0
        S["filter_removed_positive"] += before > after
        z = next(members(witnesses & MB))
        cases[w, x] = (z, deg[x], deg[z], before, after,
                       tuple((y, deg[y]) for y in members(eligible)))
        kind = "failure" if not after else "detected"
        key = (L[w], I.bit_count(), eligible.bit_count(), L[x], word[w], word[x])
        if kind not in best or key < best[kind][0]:
            best[kind] = (key, w, x)

print("elements", n, "maxima", len(M), "downward_edges", sum(L))
cols = ("tops", "tops_with_positive", "comparable_max_pairs", "positive_starts",
        "zero_below_positive", "filter_removed_positive", "ordinary_misses",
        "parabolic_misses", "largest_defect")
print("c_count", *cols)
for k, S in enumerate(stats):
    print(k, *(S[c] for c in cols))
print("positive_neighbor_histogram (before,after):frequency", sorted(hist.items()))
print("first_positive (w,length_w,z,degree_z)", example_positive)

def embedding(x, y):
    paths = {0: ()}
    for j, s in enumerate(word[y], 1):
        for v, path in list(paths.items()):
            u = step[s][v]
            if u >= 0 and L[u] == L[v]+1 and ideal[x] & B[u]:
                paths.setdefault(u, path + (j,))
    return paths[x]

if best:
    kind = "failure" if "failure" in best else "detected"
    _, w, x = best[kind]
    z, dx, dz, before, after, eligible = cases[w, x]
    I = ideal[w]
    print("shortest", kind, "w", word[w], "length_w", L[w], "ideal_size", I.bit_count())
    print("x", word[x], "degree", dx, "z", word[z], "degree", dz)
    print("1-based subword positions: x in z", embedding(x, z), "z in w", embedding(z, w))
    print("positive upward neighbors before/after:", before, after)
    print("all eligible upward neighbors (word,full_degree):", [(word[y], d) for y, d in eligible])
    print("all positive upward neighbors (word,full_degree):",
          [(word[y], (adj[y] & I).bit_count()) for y in members(up[x] & I)
           if (adj[y] & I).bit_count() > L[w]])
    for v, d in ((x, dx), (z, dz), *eligible):
        assert sum(reflection_difference(y, v) for y in members(I)) == d
    print("Certificate degrees independently verified by cyclic reduction over the entire ideal.")
```
