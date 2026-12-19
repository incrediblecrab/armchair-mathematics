```python
from itertools import combinations, permutations
from collections import Counter
import base64, zlib
import numpy as np

def digits(k):
    return ((np.arange(3**k, dtype=np.int32)[:, None] //
             (3**np.arange(k-1, -1, -1))) % 3).astype(np.int16)

raw = zlib.decompress(base64.b64decode(
    "eNpjYACCTyCC8SOIZPoAIlnegZgs70FsjlcgSXYQycQGIllY34AkWUFsBt6nIJLvCUiWB0SycIFJ3ocgXVK3QOKSIJJFHExKPQCJaJ8AsVVOgUjVk0BSSv4oiFQ4AjLMbxeQ1EwsYWDQqL34HAD1qhtb"))
keys = np.frombuffer(raw, dtype=np.uint8).reshape(27, 6)
M, V, U = digits(5), digits(6), digits(11)
pw = 3**np.arange(5, -1, -1)
bits = 1 << np.arange(11)
twos = (U == 2) @ bits
weight = U.sum(1)
synd_by_sum = [np.flatnonzero(V.sum(1) % 3 == j) for j in range(3)]
lines = M[(M != 0).any(1) & (M[np.arange(len(M)), (M != 0).argmax(1)] == 1)]
assert len(lines) == 121

profiles = []
for i, j in permutations(range(11), 2):
    profiles.append(("6,7", (i,j), 1 << i, (1 << i) | (1 << j)))
for ijk in combinations(range(11), 3):
    profiles.append(("7,7,7", ijk, 0, sum(1 << i for i in ijk)))

survivors = []
stats = Counter()
for wi, key in enumerate(keys):
    A = M[key].T
    assert np.all((1 + A.sum(1)) % 3 == 0)
    def syndrome(v):
        return (v[..., 5:] - v[..., :5] @ A) % 3
    synd = syndrome(U) @ pw
    lows = np.column_stack((lines, lines @ A % 3))
    assert not np.any(lows.sum(1) == 15) and not np.any(((-lows) % 3).sum(1) == 15)
    constraints = []
    for b in lows:
        nb = (-b) % 3
        h, nh = (45 - int(b.sum())) // 3, (45 - int(nb.sum())) // 3
        # If d is the high part above b, negation gives
        # -d-1_{b!=0} above nb. Both cosets must miss the target.
        s = synd_by_sum[h % 3]
        ns = ((-V[s] - syndrome((b != 0).astype(np.int16))) % 3) @ pw
        assert np.all(V[ns].sum(1) % 3 == nh % 3)
        constraints.append((h, nh, s, ns, int((b == 1) @ bits), int((b == 2) @ bits)))

    cover = {}
    def covered(h, bad):
        key = (h, bad)
        if key not in cover:
            a = synd[(weight == h) & ((twos & bad) == 0)]
            cover[key] = np.bincount(a, minlength=729) != 0
        return cover[key]

    left = Counter()
    for profile, coords, six, reduced in profiles:
        for index, (h, nh, s, ns, ones, twos_low) in enumerate(constraints):
            # With capacity 6, low 1 or 2 forbids high 2;
            # with capacity 7, only low 2 forbids high 2.
            bad = (six & ones) | (reduced & twos_low)
            nbad = (six & twos_low) | (reduced & ones)
            if np.all(covered(h, bad)[s] | covered(nh, nbad)[ns]):
                stats[profile, "rejected"] += 1
                break
        else:
            left[profile] += 1
            survivors.append((wi, profile, coords))
            stats[profile, "survived"] += 1
    print("W", wi, "surviving placements out of (110,165):",
          (left["6,7"], left["7,7,7"]), flush=True)
print("totals:", sorted(stats.items()))
print("first surviving placements (zero-based):", survivors[:15])
```
