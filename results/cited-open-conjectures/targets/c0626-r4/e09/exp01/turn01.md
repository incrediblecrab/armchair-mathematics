```python
import itertools as it
import json, zlib, base64
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

v = np.arange(64)
C = np.stack([(v >> s) & 3 for s in (0, 2, 4)], axis=1)
pw = np.array([1, 4, 16])
add = ((C[:, None] + C[None, :]) % 4) @ pw
neg = (-C % 4) @ pw
sub = add[:, neg]
E = (1, 4, 16)
perm = [C[:, p] @ pw for p in it.permutations(range(3))]
def basis(a, b, c):
    a, b, c = a & 21, b & 21, c & 21
    return 0 not in (a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c)

Fs = [f for f in it.combinations(range(64), 3) if basis(*f)]
reps = sorted({min(tuple(sorted(int(p[x]) for x in f)) for p in perm) for f in Fs})
assert (len(Fs), len(reps)) == (14336, 2456)

m = np.array(list(it.product(range(4), repeat=6)), dtype=np.int16)
length = m.sum(axis=1)
take = [np.where(length == l)[0] for l in range(13)]
hs = np.array(list(it.product(range(2), repeat=3)))
height = ((m[:, 3:] @ hs.T) & 1).T
ix = np.arange(128)
plus = add[ix[:, None] % 64, ix[None, :] % 64] + ((ix[:, None] ^ ix[None, :]) & 64)
seen = [set() for _ in range(4)]
label_counts = Counter()
for f in reps:
    loc = neg[((m @ C[list(E + f)]) % 4) @ pw]
    for h in height:
        loc_h = loc + 64 * h
        if np.any(loc_h[take[12]] == 0):
            continue
        def extend(ex, holes):
            d = len(ex)
            key = f + ex
            seen[d].add(key)
            if d == 3:
                label_counts[key] += 1
                return
            for g in np.flatnonzero(holes[-1]):
                x = int(g % 64)
                if ex and x < ex[-1]:
                    continue
                new = [a & b[plus[g]] for a, b in zip(holes[1:], holes[:-1])]
                extend(ex + (x,), new)
        holes = [np.bincount(loc_h[take[l]], minlength=128) == 0 for l in (9, 10, 11)]
        extend((), holes)

prefixes = sorted(seen[3])
print("prefix counts:", [len(s) for s in seen], "normalized labeled paths:", sum(label_counts.values()))
assert [len(s) for s in seen] == [880, 5096, 4356, 736]

# Group prefixes by affine equivalence, retaining the six designated triples
# as an unordered multiset. A frame sends three of those terms to E; the
# preimage of zero ranges over all 64 choices. Translation preserves 12-sums.
inv = np.zeros((64, 64, 64, 64), dtype=np.uint8)
for a in range(64):
    pairs = [(b, c) for b in range(64) for c in range(64) if basis(a, b, c)]
    if not pairs:
        continue
    b, c = np.array(pairs).T
    mat = np.stack([np.broadcast_to(C[a], (len(b), 3)), C[b], C[c]], axis=1)
    img = ((C @ mat) % 4) @ pw
    inv[a, b[:, None], c[:, None], img] = v

tri = np.array(list(it.permutations(range(6), 3)))
classes = defaultdict(list)
for f, group in it.groupby(prefixes, key=lambda p: p[:3]):
    core = np.array(E + f)
    d = sub[core[None, :], v[:, None]]
    A, B, K = (d[:, tri[:, i]] for i in range(3))
    a, b, c = (u & 21 for u in (A, B, K))
    ok = a*b*c*(a ^ b)*(a ^ c)*(b ^ c)*(a ^ b ^ c) != 0
    orig = np.where(ok)[0]
    maps = inv[A[ok], B[ok], K[ok]]
    maps = np.take_along_axis(maps, sub[v[None, :], orig[:, None]], axis=1)
    corekeys = np.sort(maps[:, core], axis=1).astype(np.int64) @ (64**np.arange(5, -1, -1))
    kc = int(corekeys.min())
    maps = maps[corekeys == kc]
    for p in group:
        extkeys = np.sort(maps[:, list(p[3:])], axis=1).astype(np.int64) @ [4096, 64, 1]
        classes[kc, int(extkeys.min())].append(p)

data = [(list(ps[0]), len(ps)) for _, ps in sorted(classes.items())]
payload = base64.b85encode(zlib.compress(json.dumps(data, separators=(',', ':')).encode(), 9)).decode()
Path("egz23_affine_reps.json").write_text(json.dumps(data))
print("affine prefix classes:", len(data), "class sizes:", sorted(Counter(n for _, n in data).items()))
print("representatives with weights (compressed backup):", payload)
```
