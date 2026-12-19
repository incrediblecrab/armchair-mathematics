```python
from collections import Counter
import networkx as nx
import numpy as np

L = nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok, emb = nx.check_planarity(L)
assert ok and set(L) == set(range(18))
seen = set()
faces = sorted(tuple(sorted(emb.traverse_face(u, v, seen)))
               for u, v in emb.edges if (u, v) not in seen)
assert len(faces) == 32 and all(len(f) == 3 for f in faces)
F = [f for f in faces if 4 not in f]
r = list(emb.neighbors_cw_order(4))
rim = min(tuple(s[i:] + s[:i]) for s in (r, r[::-1]) for i in range(len(r)))
Q = [tuple(rim[(i+j) % len(rim)] for j in range(3)) for i in range(len(rim))]
qi = {frozenset(q): i for i, q in enumerate(Q)}
vm = lambda vs: sum(1 << v for v in vs)
fm = list(map(vm, F))
full = (1 << 18) - 1
facefull = (1 << len(F)) - 1

# Every protected set is {4} plus a subset of the other 17 vertices.
# The two restored bounded faces contain 4 and hence cannot be marked.
inc = [sum(1 << j for j, f in enumerate(f) if False) for f in []]
inc = [sum(1 << j for j, f in enumerate(F) if v in f)
       for v in range(18) if v != 4]
N = 1 << 17
blocked = [0] * N
for s in range(1, N):
    b = s & -s
    blocked[s] = blocked[s ^ b] | inc[b.bit_length()-1]
marks = []
for m in sorted({facefull ^ h for h in blocked}):
    ff = tuple(j for j in range(len(F)) if m >> j & 1)
    t = 0
    for j in ff:
        t |= fm[j]
    untouched = tuple(v for v in range(18) if not (t >> v & 1))
    assert 4 in untouched and m == sum(1 << j for j, h in enumerate(fm) if h & t == h)
    marks.append((m, ff, untouched))
assert len(marks) == 8142

# Automorphisms may move vertex 17. Global XOR translation repins the image
# coloring uniquely, preserving the binary and the four-color counts.
auts = [p for p in nx.algorithms.isomorphism.GraphMatcher(L, L).isomorphisms_iter()
        if p[4] == 4]
assert all({tuple(sorted(p[v] for v in f)) for f in F} == set(F) for p in auts)
print("rim", rim, "automorphisms fixing 4", len(auts), flush=True)

x = np.arange(N, dtype=np.int32)
cache = {}
def testbits(h):
    if h not in cache:
        y = x & h
        cache[h] = int.from_bytes(np.packbits((y != 0) & (y != h),
                                               bitorder="little").tobytes(), "little")
    return cache[h]

def indicator(bits):
    return np.unpackbits(np.frombuffer(bits.to_bytes(N//8, "little"), dtype=np.uint8),
                         bitorder="little")

scratch = np.empty(N//2, dtype=np.int32)
def walsh_count(bits):
    a = indicator(bits).astype(np.int32)
    for k in range(17):
        w = 1 << k
        z = a.reshape(-1, 2, w)
        tmp = scratch.reshape(-1, w)
        tmp[:] = z[:, 0]
        np.add(tmp, z[:, 1], out=z[:, 0])
        np.subtract(tmp, z[:, 1], out=z[:, 1])
    assert int(a[0]) == bits.bit_count()
    aa = a.astype(np.int64)
    num = int((aa * aa * aa).sum(dtype=np.int64))
    assert num >= 0 and num % N == 0
    return num // N

allbits = (1 << N) - 1
facebits = [testbits(h) for h in fm]
base = {}
for m, ff, untouched in marks:
    b = allbits
    for j in ff:
        b &= facebits[j]
    base[m] = b

def core(q):
    H = L.copy()
    H.remove_edges_from((4, v) for v in rim if v not in q)
    assert min(dict(H.degree()).values()) >= 3 and set(H[4]) == set(q)
    return H

freq = Counter()
by_size = {}
best = None
todo = set(range(len(Q)))
while todo:
    i = min(todo)
    q = Q[i]
    orb = {qi[frozenset(p[v] for v in q)] for p in auts}
    assert i in orb and orb <= todo
    todo -= orb
    H = core(q)
    nbits = [testbits(vm(H[v])) for v in range(18)]
    local = Counter()
    special = {}
    for m, ff, untouched in marks:
        b = base[m]
        for v in untouched:
            b &= nbits[v]
        c = walsh_count(b)
        local[c] += 1
        u = len(untouched)
        by_size[u] = min(c, by_size.get(u, c))
        if m in (0, facefull):
            special[m] = c
        if best is None or c < best[0]:
            best = (c, q, ff, untouched, b)
    for c, n in local.items():
        freq[c] += n * len(orb)
    print("triple orbit", [Q[j] for j in sorted(orb)], "markings per triple", sum(local.values()),
          "least", min(local), "ties per triple", local[min(local)],
          "unmarked", special[0], "fully eligible marked", special[facefull], flush=True)

assert sum(freq.values()) == 8142 * len(Q)
c, q, ff, untouched, b = best
print("total", sum(freq.values()), "zero", freq[0], "lowest count:multiplicity",
      sorted(freq.items())[:6], "range", (min(freq), max(freq)))
print("min by actual untouched size", sorted(by_size.items()))
print("minimizer: rim triple", q, "actual untouched", untouched,
      "marked faces", [F[j] for j in ff], "|B|", b.bit_count(), "pinned core count", c)

# Independent ordered XOR-pair enumeration, also recovering a full graph witness.
a = indicator(b)
S = np.flatnonzero(a)
direct = 0
pair = None
for s in S:
    good = a[S ^ s]
    direct += int(good.sum())
    if pair is None and good.any():
        pair = int(s), int(S[np.flatnonzero(good)[0]])
assert direct == c
print("direct XOR count", direct)
if pair is not None:
    s, t = pair
    colors = [((s >> v) & 1) + 2*((t >> v) & 1) for v in range(18)]
    H = core(q)
    for j in ff:
        f = F[j]
        missing = set(range(4)) - {colors[v] for v in f}
        assert len(missing) == 1
        center = len(colors)
        H.add_edges_from((center, v) for v in f)
        colors.append(missing.pop())
    sees = [len({colors[w] for w in H[v]}) for v in range(len(colors))]
    assert colors[17] == 0 and all(sees[v] >= min(H.degree(v), 3) for v in H)
    print("minimizer witness (core then centers in printed face order)",
          "".join(map(str, colors)), "neighbor-color histogram", sorted(Counter(sees).items()))
```
