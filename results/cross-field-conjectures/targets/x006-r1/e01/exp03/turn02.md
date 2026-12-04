```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Can the same union S always be split by a pair, even when its two
# members independently choose arbitrary magnitudes and signs at column 6?
signs = [-1 if c == "-" else 1 for c in "--++-++-+-"]
base = np.array(list(product((1, 2, 3), repeat=10)), dtype=np.int16) * np.array(signs, dtype=np.int16)
rows = np.concatenate((base, base.copy()))
N = len(base)
rows[N:, 5] *= -1
L = len(rows)
F = np.empty((1024, L), dtype=np.bool_)
for lo in range(0, L, 256):
    r = rows[lo:lo+256]
    h = np.zeros((len(r), 1), dtype=np.int16)
    repair = h.copy()
    ok = np.ones_like(h, dtype=bool)
    total = np.zeros((len(r), 1), dtype=np.int16)
    for t in range(10):
        q = r[:, t:t+1]
        total += q
        h = np.concatenate((h, h + q), axis=1)
        repair = np.concatenate((np.maximum(repair, q), np.maximum(repair, -q)), axis=1)
        ok = np.tile(ok, (1, 2)) & (4 * (h + repair) >= total)
    F[:, lo:lo+len(r)] = ok.T

def minimal_profiles(profiles):
    # A passing partition for a smaller profile works for any superset.
    a = np.unique(profiles)
    out = []
    while a.size:
        x = a[0]
        out.append(int(x))
        a = a[(a & x) != x]
    return out

pairs = ((0, 0), (0, 1), (1, 1))  # 0 = positive column six; 1 = negative
universal = {p: set() for p in pairs}
maxprofiles = Counter()
for k in (4, 5, 6):
    w = 1 << k
    for pos in combinations(range(10), k):
        sub = [0]
        for j in pos:
            sub += [s | (1 << j) for s in sub]
        # Bit j says whether the j-th submask of this union is fair.
        b = np.packbits(F[sub], axis=0, bitorder="little")
        dtype = {4: np.uint16, 5: np.uint32, 6: np.uint64}[k]
        prof = np.zeros(L, dtype=dtype)
        for i in reversed(range(len(b))):
            prof = (prof << 8) | b[i]
        P = [minimal_profiles(prof[:N]), minimal_profiles(prof[N:])]
        Q = [[int(f"{x:0{w}b}"[::-1], 2) for x in group] for group in P]
        for c, group in enumerate(P):
            maxprofiles[k, c] = max(maxprofiles[k, c], len(group))
        for a, d in pairs:
            # Submask index j has complementary submask index w-1-j.
            if all(x & y for x in P[a] for y in Q[d]):
                universal[a, d].add(sub[-1])

print("all possible rows", L, "per sign at column 6", N)
print("largest minimal-profile antichains by (union size, sign class)", sorted(maxprofiles.items()))
for p in pairs:
    print("pair", p, "universally splittable unions by size",
          sorted(Counter(s.bit_count() for s in universal[p]).items()))

common = set.intersection(*universal.values())
both = sorted(s for s in common if (1023 ^ s) in common)
print("sign-independent compatible union lower bound", len(both), "examples", both[:12])
for p, q in combinations_with_replacement(pairs, 2):
    splits = sorted(s for s in universal[p] if (1023 ^ s) in universal[q])
    print("quartet sign classes", p, q, "guaranteed compatible unions", len(splits),
          "by size", sorted(Counter(s.bit_count() for s in splits).items()), "examples", splits[:5])
```
