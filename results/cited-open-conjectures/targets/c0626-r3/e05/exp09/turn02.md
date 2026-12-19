```python
from itertools import product, combinations
from math import comb, prod
from collections import Counter
import numpy as np

# Use only the face v_4=0, with pairs (i,7-i) for i=0,1,2,3.
V = np.array([[(v >> b) & 1 for b in range(3)] for v in range(8)])
cap = [8]*6 + [2]*2
patterns = [tuple(0 if i == k else 2 for i in range(4)) for k in range(4)]
patterns += [tuple(1 if i in p else 2 for i in range(4))
             for p in combinations(range(4), 2)]
radix = np.array([1, 3, 9])
tables = []
for w in patterns:
    r = np.array([w[min(v, 7-v)] for v in range(8)])
    assert r.sum() == 12 and np.array_equal(r @ V, [6, 6, 6])
    table = np.zeros(27, dtype=np.int64)
    for z in product(range(3), repeat=6):
        if sum(z) != 8:
            continue
        x = r.copy()
        x[:6] += 3*np.array(z)
        assert x.sum() == 36 and all(0 <= n <= m for n, m in zip(x, cap))
        idx = int(((np.array(z) @ V[:6]) % 3) @ radix)
        table[idx] += prod(comb(m, int(n)) for m, n in zip(cap, x))
    assert np.all(table > 0)
    tables.append(table)

scalar = Counter(sum(sum(a*b for a,b in zip(w, s)) % 3 == 0 for w in patterns)
                 for s in product(range(3), repeat=4))
print("fourth-coordinate pair sums: #compatible patterns -> #assignments:", sorted(scalar.items()))

# For these patterns only s_i=h_i+h_(7-i) matters. Subtract s_0 from
# all four: sum(w)=6, so every target is unchanged in every coordinate.
# Enumerate the three remaining four-vectors, with no restriction.
H = ((np.arange(81**3)[:, None] // (3**np.arange(12))) % 3).astype(np.int8)
S = H.reshape(-1, 3, 4)
counts = np.zeros(len(S), dtype=np.int64)
for w, table in zip(patterns, tables):
    carry = np.einsum("i,nij->nj", np.array(w[1:], dtype=np.int8), S) % 3
    target = ((-2-carry[:, :3]) % 3) @ radix
    counts += (carry[:, 3] == 0) * table[target]
i = int(counts.argmin())
print("normalized pair-sum assignments tested:", len(S))
print("exact min indexed N36 restricted to ten disjoint patterns:", int(counts[i]))
print("number attaining min:", int(np.count_nonzero(counts == counts[i])))
print("minimizing pair sums:", [[0]*4] + S[i].tolist())
```
