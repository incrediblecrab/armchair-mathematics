```python
from itertools import combinations, combinations_with_replacement
from math import comb
import numpy as np

P = tuple((i, i + 1) for i in range(5))
extra = sorted(set(combinations(range(6), 2)) - set(P))
graphs = []
for H in combinations(extra, 6):
    E = P + H
    odd = tuple(v for v in range(6) if sum(v in e for e in E) % 2)
    graphs.append((odd in E, E))
print("Graphs with / without a ten-arc even subgraph:",
      sum(b for b, _ in graphs), sum(not b for b, _ in graphs), flush=True)

n = 8**6
D = np.empty((11, n), dtype=np.int8)
ix = np.arange(n, dtype=np.int32)
for j in range(6):
    D[5 + j] = (ix >> (3*j)) & 7
pairs = list(combinations_with_replacement(range(11), 2))
choose = np.array([[comb(m, a) if a <= m else 0 for a in range(8)]
                   for m in range(8)], dtype=np.int64)

# Split weights before summing: neither matrix product can overflow int64.
base = 1 << 30
assert 35**11 < 2**63
assert n * 49 * max(base - 1, 35**11 // base) < 2**63
stats = {b: dict(profiles=0, zeros=0, minimum=None, maximum=0, ties=0,
                 universal_graphs=0, min_universal_flows=None) for b in (False, True)}
records = {}

for has_even_ten, E in graphs:
    s = stats[has_even_ten]
    D[:5] = 0
    for j, (u, v) in enumerate(E[5:]):
        D[u:v] -= D[5+j]  # Cancel the chord's flow across every cut it crosses.
    D[:5] &= 7
    lengths = D.sum(axis=0, dtype=np.int16)
    assert not np.any(lengths == 8)
    d = np.ascontiguousarray(D[:, lengths == 40])
    universal = int(np.count_nonzero(np.all(d <= 5, axis=0)))
    s["universal_graphs"] += int(universal > 0)
    if s["min_universal_flows"] is None or universal < s["min_universal_flows"]:
        s["min_universal_flows"] = universal

    w = choose[7, d].prod(axis=0, dtype=np.int64)
    z = np.vstack((7 - d, np.ones(d.shape[1], dtype=np.int8))).astype(np.int64)
    lo = (z * (w % base)) @ z.T
    hi = (z * (w // base)) @ z.T
    M = lo.astype(object) + base * hi.astype(object)

    counts = []
    checksum = 0
    for i, j in pairs:
        if i == j:
            num, den, ways = M[i, i] - M[i, 11], 42, comb(7, 2)
        else:
            num, den, ways = M[i, j], 49, 49
        count, rem = divmod(int(num), den)
        assert rem == 0
        counts.append(count)
        checksum += ways * count
    # Each indexed 40-hit avoids exactly 37 of the original 77 indices.
    assert checksum == comb(37, 2) * M[11, 11]
    low = min(counts)
    s["profiles"] += len(counts)
    s["zeros"] += counts.count(0)
    s["maximum"] = max(s["maximum"], max(counts))
    if s["minimum"] is None or low < s["minimum"]:
        s["minimum"], s["ties"] = low, 0
        i, j = pairs[counts.index(low)]
        cap = np.full(11, 7, dtype=np.int8)
        cap[i] -= 1
        cap[j] -= 1
        direct = choose[cap[:, None], d].prod(axis=0, dtype=np.int64)
        assert sum(map(int, direct)) == low
        record = dict(edges=E, deleted=(E[i], E[j]), capacities=cap.tolist(),
                      direct_N40=low, feasible_flows=int(np.count_nonzero(direct)))
        if low:
            a = int(np.argmax(direct))
            witness = d[:, a].tolist()
            balance = [0]*6
            for (u, v), t in zip(E, witness):
                balance[u] -= t
                balance[v] += t
            assert sum(witness) == 40 and all(x % 8 == 0 for x in balance)
            record.update(witness=witness, balance=balance,
                          indexed_from_witness=int(direct[a]))
        records[has_even_ten] = record
    if low == s["minimum"]:
        s["ties"] += counts.count(low)

for b in (False, True):
    print("has_even_ten =", b, stats[b])
    print("first minimizing profile:", records[b])
```
