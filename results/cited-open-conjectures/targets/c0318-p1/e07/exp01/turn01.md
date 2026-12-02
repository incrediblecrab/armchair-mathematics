```python
from collections import Counter
from functools import cache, lru_cache
from hashlib import sha256
from struct import pack
from time import monotonic

start = monotonic()
n = 14
chords = [(a, b) for a in range(n) for b in range(a + 2, n)
          if (a, b) != (0, n - 1)]
D = {c: 1 << i for i, c in enumerate(chords)}
ear = D[1, 13]
assert len(D) == 77

@cache
def triang(a, b):
    if b - a <= 2:
        return (0,)
    out = []
    for k in range(a + 1, b):
        sides = D.get((a, k), 0) | D.get((k, b), 0)
        out.extend(sides | x | y for x in triang(a, k) for y in triang(k, b))
    return tuple(out)

def rotated_chord(a, b):
    return D[tuple(sorted(((a + 1) % n, (b + 1) % n)))]

rotbit = [rotated_chord(*c) for c in chords]
chunks = []
for k in range(0, len(chords), 8):
    tab = [0] * (1 << min(8, len(chords) - k))
    for x in range(1, len(tab)):
        t = x & -x
        tab[x] = tab[x ^ t] | rotbit[k + t.bit_length() - 1]
    chunks.append(tab)

def rotate(x):
    y = 0
    for tab in chunks:
        y |= tab[x & 255]
        x >>= 8
    return y

T = sorted(triang(0, 13))
triang.cache_clear()
left = set(T)
assert len(T) == len(left) == 208012
assert all(x.bit_count() == 11 for x in T)
O = []
for x in T:
    if x not in left:
        continue
    orbit = []
    y = x
    while True:
        left.remove(y)
        orbit.append(y)
        y = rotate(y)
        if y == x:
            break
    O.append(tuple(orbit))
assert not left
del left, T
N = len(O)
L = list(map(len, O))
q = [sum(bool(x & ear) for x in o) for o in O]
assert Counter(L) == {7: 132, 14: 14792} and sum(q) == 58786
assert O[0][0] == sum(D[0, b] for b in range(2, 13))

def rol(x, s, l):
    s %= l
    return ((x << s) & ((1 << l) - 1)) | (x >> (l - s))

canon = {}
for l in (7, 14):
    c = [-1] * (1 << l)
    for x in range(len(c)):
        if c[x] < 0:
            for j in range(l):
                c[rol(x, j, l)] = x
    canon[l] = c

# Intern equal within-orbit intersection graphs; w still covers every subset.
type_ids = {}
tid, W, reps = [], [], []
for o in O:
    l = len(o)
    h = sum(1 << j for j in range(1, l) if o[0] & o[j])
    key = l, h
    if key not in type_ids:
        type_ids[key] = len(W)
        adj = [rol(h, i, l) for i in range(l)]
        w = bytearray(1 << l)
        us = [0]
        for m in range(1, len(w)):
            bit = m & -m
            rest = m ^ bit
            w[m] = max(w[rest], 1 + w[rest & adj[bit.bit_length() - 1]])
            if canon[l][m] == m and w[m] == m.bit_count():
                us.append(m)
        W.append(w)
        reps.append(us)
    tid.append(type_ids[key])

alpha = [W[t][-1] for t in tid]
defect = [a - b for a, b in zip(alpha, q)]
assert min(defect) >= 0
marked = [i for i in range(N) if defect[i]]
good = [i for i in range(N) if not defect[i]]
print("orbits, graph types, marked:", N, len(W), len(marked))
print("singleton (ear count, excess):", sorted(Counter(zip(q, defect)).items()), flush=True)

# Common-neighbor masks for clique representatives and their prefixes.
patterns = {0}
for us in reps:
    for u in us:
        while u not in patterns:
            patterns.add(u)
            u ^= 1 << (u.bit_length() - 1)
patterns = sorted(patterns)
pos = {u: i for i, u in enumerate(patterns)}
steps = [(pos[u ^ (1 << (u.bit_length() - 1))], u.bit_length() - 1)
         for u in patterns[1:]]
terms = [[(u.bit_count(), pos[u]) for u in us] for us in reps]
type_order = [(len(us), t) for t, us in enumerate(reps)]
type_len = [w.bit_length() - 1 for w in map(len, W)]

@cache
def domains(l, c):
    rows = [rol(c, i, l) for i in range(14)]
    g = [(1 << l) - 1]
    for parent, i in steps:
        g.append(g[parent] & rows[i])
    return g

@lru_cache(maxsize=180000)
def signature_max(a, b, c):
    g = domains(type_len[b], c)
    w = W[b]
    return max(size + w[g[p]] for size, p in terms[a])

bits = tuple(1 << j for j in range(14))
def pairmax(i, j):
    a, b = tid[i], tid[j]
    if type_order[a] > type_order[b]:
        a, b, i, j = b, a, j, i
    x = O[i][0]
    c = sum(bit for bit, y in zip(bits, O[j]) if x & y)
    return signature_max(a, b, canon[L[j]][c])

def tight(i, j):
    return (defect[i] <= q[j] and defect[j] <= q[i]
            and pairmax(i, j) == q[i] + q[j])

fan_neighbors = []
fan_excess = Counter()
for j in range(1, N):
    d = pairmax(0, j) - q[0] - q[j]
    assert d >= 0
    fan_excess[d] += 1
    if not d:
        fan_neighbors.append(j)
print("fan max, star, pair excess histogram:", alpha[0], q[0], sorted(fan_excess.items()))
print("fan partners by (length, star, singleton excess):",
      sorted(Counter((L[j], q[j], defect[j]) for j in fan_neighbors).items()), flush=True)

def experiment():
    if not fan_neighbors:
        return
    sample = [(137 + 1217*k) % N for k in range(64)]
    score = [sum(i != j and tight(i, j) for j in sample) for i in range(N)]
    def key(i):
        return (i != 0, score[i], -defect[i], q[i], i)
    bad_order = sorted(marked, key=key)
    good_order = sorted(good, key=key)
    order = bad_order + good_order
    bad_pool = dict.fromkeys(bad_order)
    good_pool = dict.fromkeys(good_order)
    mate = [-1] * N
    missed = []
    for s, i in enumerate(bad_order):
        if i not in bad_pool:
            continue
        del bad_pool[i]
        for pool in (bad_pool, good_pool):
            j = next((v for v in pool if tight(i, v)), None)
            if j is not None:
                del pool[j]
                mate[i], mate[j] = j, i
                break
        else:
            missed.append(i)
    print("greedy misses:", len(missed), missed[:30], "seconds:", round(monotonic()-start, 1),
          flush=True)

    # Repair by a direct edge, by releasing an unmarked endpoint, or by a
    # three-edge alternating path to a free endpoint.
    repairs = []
    for i in missed:
        if mate[i] >= 0:
            continue
        free = [v for v in order if v != i and mate[v] < 0]
        j = next((v for v in free if tight(i, v)), None)
        if j is not None:
            mate[i], mate[j] = j, i
            repairs.append((i, j))
            continue
        for j in order:
            k = mate[j]
            if k < 0 or not tight(i, j):
                continue
            if defect[k] == 0:
                mate[k] = -1
                mate[i], mate[j] = j, i
                repairs.append((i, j, k))
                break
            v = next((v for v in free if tight(k, v)), None)
            if v is not None:
                mate[i], mate[j], mate[k], mate[v] = j, i, v, k
                repairs.append((i, j, k, v))
                break
        if monotonic() - start > 240:
            break
    missing = [i for i in marked if mate[i] < 0]
    print("repairs:", len(repairs), repairs[:30], "uncovered:", len(missing), missing[:30],
          flush=True)
    if missing:
        for i in missing[:5]:
            partners = [j for j in range(N) if j != i and tight(i, j)]
            print("uncovered orbit, representative, star, max, total partners, first partners:",
                  i, hex(O[i][0]), q[i], alpha[i], len(partners), partners[:12], flush=True)
        return

    # Independent verifier: raw chord ANDs and exhaustive clique branching;
    # neither rotations nor any of the search tables are used for the bound.
    def has_clique(adj, cand, k):
        while cand.bit_count() >= k:
            b = cand & -cand
            cand ^= b
            if k == 1 or has_clique(adj, cand & adj[b.bit_length()-1], k-1):
                return True
        return False

    pairs = sorted((i, j) for i, j in enumerate(mate) if i < j)
    singles = [(i,) for i, j in enumerate(mate) if j < 0]
    blocks = singles + pairs
    assert sorted(i for block in blocks for i in block) == list(range(N))
    hs, hp = Counter(), Counter()
    for block in blocks:
        masks = [x for i in block for x in O[i]]
        z = sum(bool(x & ear) for x in masks)
        adj = [sum(1 << j for j, y in enumerate(masks) if j != k and x & y)
               for k, x in enumerate(masks)]
        assert not has_clique(adj, (1 << len(masks)) - 1, z+1), block
        (hs if len(block) == 1 else hp)[z] += 1
    total_s = sum(x*y for x, y in hs.items())
    total_p = sum(x*y for x, y in hp.items())
    assert total_s + total_p == 58786
    digest = sha256(b"".join(pack("<HH", *p) for p in pairs)).hexdigest()
    print("VERIFIED singles:", len(singles), sorted(hs.items()), "sum", total_s)
    print("VERIFIED pairs:", len(pairs), sorted(hp.items()), "sum", total_p)
    print("pair SHA256:", digest, "first pairs:", pairs[:6], "seconds:", round(monotonic()-start, 1))

experiment()
```
