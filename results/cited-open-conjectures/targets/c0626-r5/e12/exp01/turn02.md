```python
from pathlib import Path
from collections import Counter
from math import comb
import numpy as np

work = Path("egz12_cywoilo0")
powers = [3**i for i in range(7)]
add = np.zeros((1, 1), dtype=np.int16)
for p in powers:
    add = np.block([[add + p*((a+b) % 3) for b in range(3)] for a in range(3)])
neg = add.diagonal().copy()

cases = []
for r, d in [(7, 5), (6, 6)]:
    rows_list = np.loadtxt(work / f"level{d}.txt", dtype=int, ndmin=2)
    for idx, rows in enumerate(rows_list):
        # Generator [I_d | B] gives check matrix [-B^T | I_7].
        H = [int(neg[v]) for v in rows] + powers
        if r == 6:
            zeros = [j for j, p in enumerate(powers) if np.all(rows // p % 3 == 0)]
            if not zeros:
                continue
            j = zeros[0]  # All identically zero coordinates are interchangeable.
            del H[d+j]
            p = powers[j]
            H = [x % p + p*(x // (3*p)) for x in H]
        assert len(H) == 12
        cases.append((r, idx, H))

assert Counter(r for r, _, _ in cases) == {7: 637, 6: 21}
masks, ranks, ids, columns = [], [], [], []
profiles, stats = Counter(), Counter()
for r, idx, H in cases:
    n = 3**r
    F = np.zeros((16, n), dtype=np.int32)
    F[0, 0] = 1
    for v in H:
        take = add[neg[v], :n]
        for copy in range(2):
            F[1:] += F[:-1, take]
    assert list(F.sum(axis=1)) == [comb(24, j) for j in range(16)]
    assert F[14, 0] == F[15, 0] == 0
    P = np.ones((5, 2187), dtype=bool)
    for j in range(5):
        P[j, :n] = (F[14-j, neg[:n]] == 0) & (F[15-j, neg[:n]] == 0)
    assert P[0, 0]
    A = np.flatnonzero(P[1, :n])
    A = A[A != 0]
    profiles[r, len(A)] += 1
    if len(A) >= 4:
        npairs = sum(np.count_nonzero(P[2, add[a, A[i+1:]]]) for i, a in enumerate(A))
        stats[r, "inside: compatible unordered pairs"] += int(npairs)
        stats[r, "inside: parents with >=4 labels and compatible pair"] += int(npairs > 0)
    if r == 6:
        b = np.flatnonzero(P[1])
        b = b[(b != 0) & (b != 729)]
        stats[r, "outside: compatible second labels for a=e7"] += int(P[2, add[729, b]].sum())
    masks.append(P)
    ranks.append(r)
    ids.append(idx)
    columns.append(H)

np.savez_compressed(work / "layers.npz", P=np.stack(masks), rank=ranks,
                    parent=ids, H=columns)
for r in (7, 6):
    print("rank", r, "histogram (# admissible nonzero inside labels : # parents):")
    print(sorted((size, count) for (rank, size), count in profiles.items() if rank == r))
    for (rank, desc), value in stats.items():
        if rank == r:
            print(desc, value)
```
