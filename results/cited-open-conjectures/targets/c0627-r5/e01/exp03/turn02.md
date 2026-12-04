```python
from itertools import combinations, combinations_with_replacement, product
from math import comb
import numpy as np

# Directly enumerate [0,3]^11, independently of the forced-column formulas.
pairs = list(combinations(range(4), 2))
unit = np.eye(4, dtype=np.int16)
V = {
    "pairs": np.vstack(([unit[i] + unit[j] for i, j in pairs], unit,
                        np.ones((1, 4), dtype=np.int16))),
    "edges": np.vstack(([unit[j] - unit[i] for i, j in pairs], unit,
                        np.zeros((1, 4), dtype=np.int16))),
}
rows = {f: [] for f in V}
shifts = 2 * np.arange(11, dtype=np.int32)
for start in range(0, 4**11, 2**16):
    n = np.arange(start, start + 2**16, dtype=np.int32)
    x = ((n[:, None] >> shifts) & 3).astype(np.int16)
    x = x[x.sum(axis=1) == 20]
    for f, v in V.items():
        rows[f].append(x[np.all((x @ v) % 4 == 0, axis=1)])

H = np.array(list(product(range(4), repeat=6)), dtype=np.int16)
odd = H.sum(axis=1) % 2 == 1
B = np.array([[comb(c, x) if x <= c else 0 for x in range(4)]
              for c in range(4)], dtype=np.int32)

# At q=4t the rounded capacities have deficit at most 3 from (3,...,3).
# Checking exactly deficit 3 suffices by monotonicity. Also compute indexed
# counts, not just profile coverage, for all six normalized height residues.
for f in V:
    X = np.concatenate(rows[f])
    Z = ((X[:, :6] @ H.T) % 4 == 0).astype(np.uint8)
    stats = {tag: [0, 0, len(X)+1, comb(30, 20)+1, None]
             for tag in ("odd", "even")}
    for lost in combinations_with_replacement(range(11), 3):
        cap = 3 - np.bincount(lost, minlength=11)
        w = B[cap[None, :], X].prod(axis=1, dtype=np.int32)
        ok = w > 0
        z = Z[ok]
        profiles = z.sum(axis=0, dtype=np.int32)
        indexed = np.einsum("i,ij->j", w[ok], z, dtype=np.int64)
        assert np.all((profiles == 0) == (indexed == 0))
        assert np.all((profiles <= indexed) & (indexed <= comb(30, 20)))
        for tag, mask in (("odd", odd), ("even", ~odd)):
            a = stats[tag]
            ids = np.flatnonzero(mask)
            j = ids[np.argmin(indexed[ids])]
            a[0] += len(ids)
            a[1] += int(np.count_nonzero(profiles[ids] == 0))
            a[2] = min(a[2], int(profiles[ids].min()))
            if indexed[j] < a[3]:
                a[3] = int(indexed[j])
                a[4] = (cap.tolist(), H[j].tolist())
    print(f, "projected profiles", len(X))
    for tag, (total, missed, pmin, nmin, witness) in stats.items():
        print(tag, "tested", total, "missed", missed,
              "min distinct profiles", pmin, "min indexed N20", nmin,
              "indexed minimizer (cap, heights)", witness, flush=True)
```
