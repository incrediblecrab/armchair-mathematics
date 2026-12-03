```python
from itertools import product
import numpy as np

P = 3 ** np.arange(5, dtype=np.int32)
D = (np.arange(243, dtype=np.int32)[:, None] // P) % 3
W = D.sum(axis=1)
neg = (-D % 3) @ P
add = ((D[:, None, :] + D[None, :, :]) % 3) @ P
support = (D != 0).sum(axis=1)
total_bad = 0

for f, mult, expected in [
    ((1, 3, 9, 27, 161), 600, 2401),
    ((1, 3, 9, 27, 201), 2400, 14406),
    ((3, 9, 27, 81, 121), 600, 2401),
]:
    F0 = D[list(f)].T
    raw = -(D @ F0.T)
    n = (raw % 3) @ P
    carry = ((raw % 9) // 3) @ P
    lo = W + W[n]

    # H[b,h] counts all high digits v giving |v| + |b-F0 v mod 3| = h.
    H = np.array([np.bincount(W + W[add[b, n]], minlength=21)
                  for b in range(243)], dtype=np.int32)
    assert np.all(H.sum(axis=1) == 243)
    b = add[carry[:, None], neg[None, :]]
    counts = np.zeros((2, 243, 243), dtype=np.int32)
    for k, L in enumerate([44, 45]):
        good = np.flatnonzero((L - lo) % 3 == 0)
        counts[k, good] = H[b[good], ((L - lo[good]) // 3)[:, None]]

    domains = []
    for e in P:
        success = (counts[:, e, :] + counts[:, 2*e, neg]).sum(axis=0)
        domains.append(np.flatnonzero(success == 0).tolist())
    A = np.array(list(product(*domains)), dtype=np.int32)
    assert len(A) == expected
    m = len(A)
    Z = np.zeros((243, m), dtype=np.uint8)
    hits = np.zeros((2, m), dtype=np.int32)
    first = np.full(m, 6, dtype=np.int32)
    for u in range(243):
        if u:
            j = int(np.flatnonzero(D[u])[0])
            Z[u] = add[Z[u - P[j]], A[:, j]]
        c = counts[:, u, :][:, Z[u]]
        hits += c
        ok = c.sum(axis=0) > 0
        first[ok] = np.minimum(first[ok], support[u])
    assert np.all(first >= 2)

    # Cross-check the digit calculation by a direct, unrestricted 9^5 scan.
    t = (np.arange(9**5, dtype=np.int32)[:, None] // (9**np.arange(5))) % 9
    for i in {0, m-1, int(np.argmin(hits.sum(axis=0)))}:
        F = F0 + 3*D[A[i]].T
        lens = (t + (-t @ F.T) % 9).sum(axis=1)
        assert [int((lens == L).sum()) for L in (44,45)] == hits[:, i].tolist()

    bad = np.flatnonzero(first == 6)
    total_bad += mult*len(bad)
    print("F0 column codes", f, "orbit size", mult, "singleton domains",
          list(map(len, domains)), "cartesian product", m)
    print("  minimum successful support [2,3,4,5,none]:",
          np.bincount(first, minlength=7)[2:].tolist())
    print("  only44 / only45 / both / neither:",
          [int(np.sum((hits[0] > 0) == i, where=(hits[1] > 0) == j))
           for i,j in [(True,False),(False,True),(True,True),(False,False)]])
    print("  min/max number of successful unmarked count vectors:",
          int(hits.sum(axis=0).min()), int(hits.sum(axis=0).max()))
    if len(bad):
        print("  first failing A column codes (F=F0+3A):", A[bad[:20]].tolist())
print("Exact number of ordered mod-9 bases missing both lengths:", total_bad)
```
