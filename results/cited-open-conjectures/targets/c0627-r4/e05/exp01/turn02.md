```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from math import comb
import base64, gzip, json
import numpy as np

blob = (
"H4sIAAAAAAACA5WVSY4bMQxF7+I1F8VBHHIVw7v2IkAGIEayCXL3fJWqGl5Y6gRwwYb8RJGfn6rfl6+fH4/74/LpejW6bsSkVCRBRryR1o2SrtLa7UavABbCfxSdUbLSBZeDE3A+5Yx02zmLNmda/FssHxxjSfH7NSdJTXduzmhRk5EXNzLDEzPWNvIa8bheMkqK73yKt9ANtAB1uroXZcoS7d0Ayq1wBpO3Rjmtqm+xM3o0o6g1ekYXJ7GeV5CLUECeSF1vjX2raVKprdE8TkF3IZRzYcsiOhoY9a4QaugqUdXiFMXKSGgpqOJzqFO5xNxGebFwI8cpoHLifKXEanqttxxqFJwK3yn8otDe0ymMEQKPrkNgREZyThUyRyFkbv8hJHh03saWbgbFYWpYghN3UxjMYUi0fRCCR4KJjqMuQ61WGEvU2SCTb418KpNu+zgNB4hwNzxlbHhsvgVTav68ZYE6Tv/ABQOL4amQRa6Wp1kYrWOUrIlVDKyj5JAG4dGHZJg+qHDyJBR35Y5Qc4EPbOQ/HyNgMJPHiS2GFKijvdvh5OhdXqDt/XA4tzgWaOwX55MRDgPML1pcb37eFpgLb7P7VrpH2pgDQePBXX5++3F/fP/y6/6G19/tz19CRxobDAcAAA=="
)
data = json.loads(gzip.decompress(base64.b64decode(blob)))
assert not data["unresolved"]
powers = np.array([1, 3, 9, 27])

@lru_cache(None)
def subsets(n, k):
    return np.array(list(combinations(range(n), k)), dtype=np.int16)

def sums(points, k):
    return (points[subsets(len(points), k)].sum(axis=1) % 3) @ powers

stats = defaultdict(list)
example = None
for d, labels, b, masks in data["misses"]:
    n = len(labels)
    assert d == 4 and n+b == 16
    A = (np.array(labels)[:, None] // powers) % 3
    single_ids = np.tile(np.arange(n), 2)
    sextets = np.flatnonzero(sums(A[single_ids], 6) == 0)
    for mask in masks:
        w = np.array([1 + ((mask >> i) & 1) for i in range(n)])
        token_ids = np.repeat(np.arange(n), w)
        tokens = A[token_ids]
        assert not np.any(sums(tokens, 12) == 0)
        ten = sums(tokens, 10)
        fibers = np.bincount(ten, minlength=81)
        least = int(fibers.min())
        assert len(sextets) and least > 0
        # The six reserved indices and the ten whole triples come
        # from disjoint pools. Their union determines both choices.
        floor = len(sextets) * least
        stats[n].append((len(sextets), least, floor))
        if n == 10 and (example is None or floor < example[0]):
            singles = single_ids[subsets(2*n, 6)[sextets[0]]]
            carry = A[singles].sum(axis=0) // 3
            wanted = int((-carry % 3) @ powers)
            used = token_ids[subsets(16, 10)[np.flatnonzero(ten == wanted)[0]]]
            take = np.bincount(singles, minlength=n) + 3*np.bincount(used, minlength=n)
            example = floor, A.copy(), 3*w+2, take

assert {n:len(v) for n,v in stats.items()} == {8:1, 9:16, 10:94}
for n, rows in sorted(stats.items()):
    print("profile", (n,16-n), "misses", len(rows),
          "ranges (indexed residue-zero sextets, least ten-token fiber, "
          "guaranteed indexed witnesses):",
          [(min(c), max(c)) for c in zip(*rows)])

floor, A, mult, take = example
assert mult.sum() == 68 and take.sum() == 36 and np.all(take <= mult)
assert not np.any((take @ A) % 9)
print("Canonical lift of a (10,6) triple-only miss:")
print("points", A.tolist(), "multiplicities", mult.tolist())
print("take", take.tolist(), "integer sum", (take @ A).tolist())

# Independent indexed DP in C_9^4, using unbounded Python integers.
dp = np.zeros((37,9,9,9,9), dtype=object)
dp[0,0,0,0,0] = 1
i = 0
for point, m in zip(A, mult):
    for _ in range(m):
        i += 1
        h = min(i,36)
        dp[1:h+1] += np.roll(dp[:h], tuple(point), axis=(1,2,3,4))
assert sum(dp[36].flat) == comb(68,36)
assert dp[36,0,0,0,0] >= floor
print("A_68(36,0) =", dp[36,0,0,0,0])
```
