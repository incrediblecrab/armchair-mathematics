```python
from collections import Counter
from itertools import combinations_with_replacement as cwr
from math import factorial, prod
from time import monotonic
import base64, zlib
import numpy as np

# Extend the exhaustive F_2^5 experiment to k=7. Use full GL(5,2)
# orbits for graphs and translation orbits of cop multisets for games.
start = monotonic()
N, F = 32, (1 << 32) - 1

def bits(x):
    x = int(x)
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def byte_tables(perms):
    p = np.left_shift(np.uint16(1), np.asarray(perms, dtype=np.uint16)).T
    out = []
    for off in (0, 8):
        tab = np.zeros((256, p.shape[1]), dtype=np.uint16)
        for a in range(1, 256):
            tab[a] = tab[a & (a-1)] | p[off + (a & -a).bit_length()-1]
        out.append(tab)
    return out

linear = [[0]]
for _ in range(4):
    linear = [row + [x ^ d for x in row] for row in linear
              for d in range(1, 16) if d not in row]
keys = {tuple(p[i] for i in (1, 2, 4, 8)): j for j, p in enumerate(linear)}
inv = np.array([keys[tuple(p.index(i) for i in (1, 2, 4, 8))]
                for p in linear], dtype=np.intp)
lo, hi = byte_tables(linear)
del linear, keys
tl, th = byte_tables([[v ^ t for v in range(16)] for t in range(16)])
m = np.arange(65536)
translations = tl[m & 255] | th[m >> 8]
canon = translations.min(axis=1)
sz = np.bincount(canon, minlength=65536)
breps = np.flatnonzero(sz).tolist()

# For any hyperplane-preserving orbit, store both its weight and the
# normalizer that identifies it after a change of hyperplane.
aidx = np.full(65536, -1, dtype=np.int32)
back = np.zeros(65536, dtype=np.intp)
areps, bred, params, weights = [], [], [], []
for a in range(0, 65536, 2):
    if aidx[a] >= 0:
        continue
    images = lo[a & 255] | hi[a >> 8]
    oa, first = np.unique(images, return_index=True)
    aidx[oa] = len(areps)
    back[oa] = inv[first]
    areps.append(a)
    stab = np.flatnonzero(images == a)
    red = np.full(65536, -1, dtype=np.int32)
    for b in breps:
        if red[b] >= 0:
            continue
        ob = np.unique(canon[lo[b & 255, stab] | hi[b >> 8, stab]])
        red[ob] = b
        params.append(a | (b << 16))
        weights.append(len(oa) * int(sz[ob].sum()))
    bred.append(red)
assert len(params) == 16664 and sum(weights) == 2**31
params = np.array(params, dtype=np.uint32)
ar = np.array(areps, dtype=np.uint32)
bred = np.array(bred)
best = params.copy()
for w in range(1, 32):
    # The kernel of x -> parity(w & x) becomes the low hyperplane.
    j = (w & -w).bit_length()-1
    p = [(x & ((1 << j)-1)) | ((x >> (j+1)) << j)
         | (((w & x).bit_count() & 1) << 4) for x in range(32)]
    transformed = np.zeros_like(params)
    for off in (0, 8, 16, 24):
        lut = np.array([sum(1 << p[off+i] for i in bits(mask))
                        for mask in range(256)], dtype=np.uint32)
        transformed |= lut[(params >> off) & 255]
    a, b = transformed & 65535, transformed >> 16
    u, ix = back[a], aidx[a]
    normalized_b = canon[lo[b & 255, u] | hi[b >> 8, u]]
    image = ar[ix] | (bred[ix, normalized_b].astype(np.uint32) << 16)
    best = np.minimum(best, image)
orbits = Counter()
for s, weight in zip(best.tolist(), weights):
    orbits[s] += weight
assert sum(orbits.values()) == 2**31
assert all(9999360 % z == 0 for z in orbits.values())
print("GL(5,2) orbits, total parameters:", len(orbits), sum(orbits.values()), flush=True)

def spans(s):
    basis = [0]*5
    for v in bits(s):
        while v:
            j = v.bit_length()-1
            if basis[j]:
                v ^= basis[j]
            else:
                basis[j] = v
                break
    return all(basis)

def adjacency(s):
    a, b = translations[s & 65535].tolist(), translations[s >> 16].tolist()
    return [x | y << 16 for x, y in zip(a, b)] + [y | x << 16 for x, y in zip(a, b)]

def pentagon(A):
    cl = [m | (1 << i) for i, m in enumerate(A)]
    for a in bits(A[0]):
        for b in bits(A[a] & ~cl[0]):
            for c in bits(A[b] & ~(cl[0] | cl[a])):
                if A[c] & A[0] & ~(cl[a] | cl[b]):
                    return True
    return False

def paths(A):
    cnt = [0]*8
    def dfs(v, blocked, j):
        cnt[j] += 1
        nxt = A[v] & ~blocked
        if j == 6:
            return not nxt
        while nxt:
            b = nxt & -nxt
            if not dfs(b.bit_length()-1, blocked | A[v], j+1):
                return False
            nxt ^= b
        return True
    if dfs(0, 1, 1):
        return [32] + [16*cnt[j] for j in range(2, 8)]

# In a game state the robber set is a 32-bit mask. An intermediate cop
# state is (unmoved multiset, moved multiset), modulo common translation.
# Canonicalization returns t, so the robber mask must ALSO be XOR-shifted.
def normalize(U, M):
    return min((tuple(sorted(x ^ t for x in U)),
                tuple(sorted(x ^ t for x in M)), t) for t in set(U or M))

tables = [list(cwr(range(N), j)) for j in range(5)]
def prepare(h):
    phases = []
    for i in range(h+1):
        u = h-i
        if u:
            pairs = (((0,)+tail, M) for tail in tables[u-1] for M in tables[i])
        else:
            pairs = (((), (0,)+tail) for tail in tables[i-1])
        phases.append([(U, M) for U, M in pairs if normalize(U, M)[2] == 0])
    C = [U for U, M in phases[0]]
    assert C == [M for U, M in phases[h]]
    hit = np.array([sum(1 << x for x in set(U)) for U in C], dtype=np.uint32)
    multiplicities = []
    for U in C:
        stab = sum(tuple(sorted(x ^ t for x in U)) == U for t in set(U))
        multiplicities.append((32//stab) * factorial(h)
                              // prod(factorial(z) for z in Counter(U).values()))
    assert sum(multiplicities) == 32**h
    layers = []
    for i in range(h):
        index = {pair: j for j, pair in enumerate(phases[i+1])}
        ix = np.empty((32, len(phases[i])), dtype=np.int32)
        shift = np.empty(ix.shape, dtype=np.uint16)
        for j, (U, M) in enumerate(phases[i]):
            # A full joint move can always be made in this fixed order.
            for s in range(32):
                u, m, t = normalize(U[1:], M+(U[0]^s,))
                ix[s, j], shift[s, j] = index[u, m], t << 8
        layers.append((ix, shift))
    return C, hit, np.array(multiplicities), layers

lut = np.array([sum(1 << (i ^ t) for i in bits(b))
                for t in range(32) for b in range(256)], dtype=np.uint32)
def xormask(value, t256):
    return (lut[t256 | (value & 255)]
            | lut[(t256 ^ 2048) | ((value >> 8) & 255)]
            | lut[(t256 ^ 4096) | ((value >> 16) & 255)]
            | lut[(t256 ^ 6144) | (value >> 24)])

cache = {}
def game(S, h):
    if h not in cache:
        cache[h] = prepare(h)
    C, hit, weight, layers = cache[h]
    steps = [0]+S
    edges = [(ix[steps], t[steps]) for ix, t in reversed(layers)]
    W = hit.copy()
    rank = 0
    while True:
        R = W.copy()
        for s in S:
            R &= xormask(W, s << 8)
        R |= hit
        T = R
        for ix, t in edges:
            T = np.bitwise_or.reduce(xormask(T[ix], t), axis=0)
        if np.array_equal(T, W):
            return int(weight[W == F].sum()), rank, (~W, ~R)
        assert np.all((T & W) == W)
        W = T
        rank += 1
        if np.all(W == F):
            return 32**h, rank, None

control = [1, 2, 16, 19, 21, 22, 25, 26, 29, 30]
g2, _, esc = game(control, 2)
assert g2 == 0 and game(control, 3)[:2] == (32768, 4)
print("Tight k=6 control: min/max escaping robber starts per cop pair:",
      min(int(v).bit_count() for v in esc[0]), max(int(v).bit_count() for v in esc[0]),
      flush=True)

hist, raw, screen = Counter(), Counter(), Counter()
closest = None
complete = True
for s, weight in sorted(orbits.items()):
    if monotonic()-start > 268:
        complete = False
        break
    screen["GL_orbits_processed"] += 1
    if not spans(s) or not spans((F-1) ^ s):
        continue
    A = adjacency(s)
    if not pentagon(A):
        continue
    P = paths(A)
    if P is None:
        continue
    k = max(5, 1 + max(i for i, count in enumerate(P, 1) if count))
    screen[f"k{k}_parameters"] += weight
    if k != 7:
        continue  # These were already tested at their sharp k on turn 3.
    S = list(bits(s))
    good, rank, cert = game(S, 4)
    if good == 0:
        print("HIT: x adjacent y iff x XOR y in S; S,k,P1..P7", S, k, P)
        print("Rows: lexicographic sorted cop 4-multisets minimal under XOR translations.")
        for phase, tab in zip(("cop", "robber"), cert):
            data = tab.astype("<u4").tobytes()
            print(phase, "escaping robber masks, uint32 LE",
                  base64.b64encode(zlib.compress(data)).decode())
        raise SystemExit
    assert good == 32**4
    c = next((h for h in (1, 2, 3) if game(S, h)[0]), 4)
    key = c, rank
    hist[key] += 1
    raw[key] += weight
    if closest is None or key > closest[0]:
        closest = (key, S, P, good)
if complete:
    assert screen["k5_parameters"] == 587016+5208
    assert screen["k6_parameters"] == 87822752+572880+74648+5208
print("exhaustive:", complete, dict(screen))
print("k=7 (exact c, max four-cop rounds): GL-orbits / connection sets")
for key in sorted(hist):
    print(key, hist[key], raw[key])
print("closest: ((c,rank), S, counts P1..P7, winning ordered placements)", closest)
```
