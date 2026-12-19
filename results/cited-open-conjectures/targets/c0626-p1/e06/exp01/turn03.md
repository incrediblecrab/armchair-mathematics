```python
import base64, zlib
import numpy as np

payload = "c-muNU}Rus;AD_y2xO>Z_{^ZdSjBjkv7U(mNqhoOyozxiQ2aQG_%X2h44@7N6!FgtE{txBUW{Qt8B}qYXd)|iaVri~@q;W!SuV1CWkFXzi+vvZD)w{iRvZBTZXY2"
cores = np.frombuffer(zlib.decompress(base64.b85decode(payload)), dtype="<u2").reshape(-1, 12)
n = 3**7
powers = 3**np.arange(7)
digits = (np.arange(n)[:, None] // powers % 3).astype(np.int32)
add = np.zeros((n, n), dtype=np.int16)
for j, w in enumerate(powers):
    add += ((digits[:, j, None] + digits[:, j]) % 3 * w).astype(np.int16)
neg = add.diagonal().copy()

# Independent of the subset DP: enumerate every vector of pair occupancies.
# Each entry 1 has two indexed realizations; entries 0 and 2 have one.
occ = (np.arange(3**12)[:, None] // (3**np.arange(12)) % 3).astype(np.int32)
length = occ.sum(axis=1)
weight = 1 << (occ == 1).sum(axis=1)
used = (length >= 12) & (length <= 15)
occ, length, weight = occ[used], length[used], weight[used]

grand = empty = 0
for i, U in enumerate(cores):
    sums = ((occ @ digits[U]) % 3) @ powers
    P = np.zeros((4, n), dtype=np.int64)
    np.add.at(P, (length-12, sums), weight)
    s = int(((-digits[U].sum(axis=0) - digits[729]) % 3) @ powers)
    fixed = P[3, 0] + P[0, neg[s]]
    cost = P[2, neg] + P[1, add[neg[s]]]
    total = zero = nmin = 0
    best = 1 << 60
    arg = None
    for a in range(n-2):
        b = np.arange(a+1, n)
        c = add[add[s, neg[a]], neg[b]]
        take = c > b
        b, c = b[take], c[take]
        if not len(b):
            continue
        # The eight subsets of A give two fixed counts and one cost per vertex.
        v = fixed + cost[a] + cost[b] + cost[c]
        total += len(v)
        zero += int(np.count_nonzero(v == 0))
        m = int(v.min())
        if m < best:
            j = int(v.argmin())
            best, nmin, arg = m, 0, (a, int(b[j]), int(c[j]))
        if m == best:
            nmin += int(np.count_nonzero(v == best))
    assert total == 796068 and best > 0
    print("core", i, "triples", total, "N15(U^2 A) minimum", best,
          "attained", nmin, "first_A", arg, "zero_counts", zero, flush=True)
    grand += total
    empty += zero
print("independent_indexed_triple_check", grand, "zeros", empty)
```
