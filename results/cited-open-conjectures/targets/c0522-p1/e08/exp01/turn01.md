```python
from itertools import permutations, combinations
from collections import Counter, defaultdict
import numpy as np

P = list(permutations(range(4)))
idx = {p: i for i, p in enumerate(P)}
mul = [[idx[tuple(a[j] for j in b)] for b in P] for a in P]
D = (2, 5, 6, 9, 10, 13, 17, 18, 22)
N = 24
FULL = (1 << N) - 1
pairs = list(combinations(range(N), 2))
ends = {(1 << u) | (1 << v): (u, v) for u, v in pairs}

def seed(right):
    return [frozenset(mul[x][d] if right else mul[d][x] for d in D)
            for x in range(N)]

def counts(edges):
    # Arithmetic modulo 65536 is exact for every entry we read:
    # at most 12 vertices, hence at most 11!! = 10395 matchings.
    p = np.zeros(1 << N, dtype=np.uint16)
    p[0] = 1
    for v in range(N):
        h = 1 << v
        for u in range(v):
            if (h | (1 << u)) in edges:
                shape = (-1, 2, 1 << u)
                p[h:2*h].reshape(shape)[:, 1, :] += p[:h].reshape(shape)[:, 0, :]
    return p

logged = 0x46a667
for right in (True, False):
    H = seed(right)
    G = {e for e, (u, v) in ends.items() if v not in H[u]}
    p = counts(G)
    seedcheck = tuple(int(p[s]) for s in
                      (logged, logged ^ (1 | (1 << 15)), FULL ^ logged))
    if seedcheck == (945, 945, 945):
        break
assert seedcheck == (945, 945, 945) and len(G) == 168
assert all(x not in H[x] and all(x in H[y] for y in H[x]) for x in range(N))
print("Seed adjacency:", "x*d" if right else "d*x", "logged counts:", seedcheck, flush=True)

wt = np.array([i.bit_count() for i in range(4096)], dtype=np.uint8)
halves = np.flatnonzero((wt[:, None] + wt[None, :] == 12).ravel()).astype(np.int32)
assert len(halves) == 2704156 and np.array_equal(halves[::-1], FULL ^ halves)

# b[S] is the largest number of seed matchings on S containing any one edge.
b = np.zeros_like(p)
for e in G:
    i, j = ends[e]
    shape = (-1, 2, 1 << (j-i-1), 2, 1 << i)
    dst = b.reshape(shape)[:, 1, :, 1, :]
    np.maximum(dst, p.reshape(shape)[:, 0, :, 0, :], out=dst)

ph, bh = p[halves], b[halves]
assert np.count_nonzero(ph == 0) == 8 and np.array_equal(ph == 0, ph[::-1] == 0)
B0 = halves[ph <= bh]
B1 = halves[(ph > bh) & (ph <= 2*bh)]
B2 = halves[(ph > 2*bh) & (ph <= 3*bh)]
print("Seed half counts in pruning bands:", len(B0), len(B1), len(B2), flush=True)
del ph, bh

def edge(u, v):
    return (1 << u) | (1 << v)

def move_key(a, b_, c, d):
    return (*sorted((a, b_)), *sorted((c, d)))

moves = set()
for a, b_ in combinations(sorted(ends.keys() - G), 2):
    if a & b_:
        continue
    i, j = ends[a]
    k, l = ends[b_]
    for c, d in ((edge(i,k), edge(j,l)), (edge(i,l), edge(j,k))):
        if c in G and d in G:
            moves.add(move_key(a, b_, c, d))

# Only group moves by proven seed automorphisms. No symmetry is assumed
# when counting the individual forced edges of a switched graph.
gens = []
for t in ((1,0,2,3), (1,2,3,0)):
    z = idx[t]
    gens.append([mul[z][x] if right else mul[x][z] for x in range(N)])
twins = defaultdict(list)
for x, row in enumerate(H):
    twins[row].append(x)
for group in twins.values():
    for u, v in zip(group, group[1:]):
        g = list(range(N))
        g[u], g[v] = v, u
        gens.append(g)
maps = [{e: edge(g[u], g[v]) for e, (u,v) in ends.items()} for g in gens]
assert all({m[e] for e in G} == G for m in maps)
left = moves.copy()
reps = []
while left:
    start = min(left)
    left.remove(start)
    stack, size = [start], 0
    while stack:
        a, b_, c, d = stack.pop()
        size += 1
        for m in maps:
            h = move_key(m[a], m[b_], m[c], m[d])
            if h in left:
                left.remove(h)
                stack.append(h)
    reps.append((start, size))
assert sum(size for _, size in reps) == len(moves)
print("Legal labelled switches:", len(moves), "move orbits:", len(reps), flush=True)

def term(s, e):
    return np.where((s & e) == e, p[s ^ e], 0).astype(np.int32)

def updated(s, move):
    a, b_, c, d = move  # add a,b_ to G; remove c,d from G
    # The only disjoint changed-edge pairs are (a,b_) and (c,d).
    return (p[s].astype(np.int32) + term(s,a) + term(s,b_) - term(s,c)
            - term(s,d) + 2*term(s,a | b_))

def analyze(move):
    a, b_, c, d = move
    four = a | b_
    assert four == c | d
    # L counts surviving seed perfect matchings. If L > b[S], S still
    # matches and no edge, old or new, belongs to all its matchings.
    # With j removed edges internal to S, L >= p[S] - j*b[S].
    s = np.concatenate((B0, B1[((B1 & c) == c) | ((B1 & d) == d)],
                        B2[(B2 & four) == four]))
    L = p[s].astype(np.int32) - term(s,c) - term(s,d) + term(s,four)
    assert np.all(L >= 0)
    keep = L <= b[s]
    s, L = s[keep], L[keep]
    x, y = updated(s,move), updated(FULL ^ s,move)
    assert np.all(x >= L) and np.all(y >= 0)
    if np.any((x > 0) != (y > 0)):
        return None
    good = x > 0
    s, x, L = s[good], x[good], L[good]
    forced = {}
    for e in sorted((G - {c,d}) | {a,b_}):
        ix = np.flatnonzero((s & e) == e)
        if e in G:
            ix = ix[p[s[ix] ^ e] >= L[ix]]
        else:
            ix = ix[L[ix] == 0]
        if ix.size:
            z = np.flatnonzero(updated(s[ix] ^ e,move) == x[ix])
            if z.size:
                forced[e] = int(s[ix[z[0]]])
    return forced

hist = Counter()
failed = 0
best = None
for move, size in reps:
    f = analyze(move)
    if f is None:
        failed += size
        continue
    disp = len(G) - len(f)
    hist[disp] += size
    if best is None or (disp, move) < best[:2]:
        best = (disp, move, f)

print("Closure failures:", failed, "passes:", sum(hist.values()))
print("Dispensable individual edges -> labelled switches:", sorted(hist.items()))
assert failed + sum(hist.values()) == len(moves)

if best is not None:
    disp, move, f = best
    a, b_, c, d = move
    switched = (G - {c,d}) | {a,b_}
    # Independent exhaustive check of the optimum, without the pruning or
    # switch-update formula. Test all complementary halves and all 168 edges.
    q = counts(switched)
    pos = q[halves] > 0
    assert np.array_equal(pos, pos[::-1])
    good = halves[pos]
    gaps = Counter()
    direct = set()
    dispensable_example = None
    for e in sorted(switched):
        s = good[(good & e) == e]
        gap = q[s].astype(np.int32) - q[s ^ e]
        i = int(np.argmin(gap))
        m = int(gap[i])
        assert m >= 0
        gaps[m] += 1
        if m == 0:
            direct.add(e)
        elif dispensable_example is None:
            dispensable_example = (ends[e], m, hex(int(s[i])))
    assert direct == set(f) and len(switched) - len(direct) == disp
    print("Minimum dispensable:", disp, "forced:", len(f),
          "unmatchable halves:", len(halves)-len(good))
    print("Best switch in H: remove", ends[a], ends[b_], "add", ends[c], ends[d])
    print("Minimum surviving matchings by edge -> number of edges:", sorted(gaps.items()))
    if dispensable_example is not None:
        print("Dispensable edge, minimum remaining count over eligible halves containing it,"
              " minimizing mask:", dispensable_example)
    for e, s in sorted(f.items()):
        assert (s & e) == e and q[s] == q[s ^ e] > 0 and q[FULL ^ s] > 0
        if disp == 0 or e == min(f):
            print("Witness (edge, half, p(half), p(half-edge endpoints), p(other half)):",
                  ends[e], hex(s), int(q[s]), int(q[s ^ e]), int(q[FULL ^ s]))
```
