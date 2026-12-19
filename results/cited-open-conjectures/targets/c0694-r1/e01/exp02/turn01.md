```python
from itertools import permutations
from collections import Counter
from hashlib import sha256
import numpy as np

V = 11**3
full = (1 << V) - 1
bits = [1 << v for v in range(V)]
closed = [0] * V
weight = np.zeros(V, dtype=np.int64)
incidence = np.zeros_like(weight)

# Encode (a,b,c) as 121*a + 11*b + c.
M = np.array([[pow(i, k, 11) for k in (1, 2, 3)] for i in range(10)],
             dtype=np.int16)
I, J = np.triu_indices(10, 1)
D = M[I] - M[J]

def encode(s):
    return (s[..., 0] * 11 + s[..., 1]) * 11 + s[..., 2]

def decode(v):
    return (v // 121, (v // 11) % 11, v % 11)

tail = np.array(list(permutations(range(7))), dtype=np.int16)
tail_odd = np.zeros(len(tail), dtype=bool)
for j in range(7):
    for i in range(j):
        tail_odd ^= tail[:, i] > tail[:, j]

p = np.empty((len(tail), 10), dtype=np.int16)
scanned = 0
saturated_at = None
trend = []
for batch, prefix in enumerate(permutations(range(10), 3), 1):
    rest = sorted(set(range(10)).difference(prefix))
    base = list(prefix) + rest
    base_odd = sum(base[i] > base[j] for j in range(10) for i in range(j)) % 2
    odd = tail_odd ^ bool(base_odd)
    p[:, :3] = prefix
    p[:, 3:] = np.asarray(rest, dtype=np.int16)[tail]
    s = (p @ M) % 11
    weight += np.bincount(encode(s[~odd]), minlength=V)

    g, so = p[odd], s[odd]
    delta = g[:, J] - g[:, I]
    # With right actions, (i j)g swaps entries i,j of g.
    rows = (so[:, 0, None] + delta * D[:, 0]) % 11
    for k in (1, 2):
        rows = rows * 11 + (so[:, k, None] + delta * D[:, k]) % 11
    if batch == 1:
        swapped = np.repeat(g[:1], 45, axis=0)
        t = np.arange(45)
        swapped[t, I], swapped[t, J] = g[0, J], g[0, I]
        assert np.array_equal(rows[0], encode((swapped @ M) % 11))
    ordered = np.sort(rows, axis=1)
    assert np.all(ordered[:, 1:] != ordered[:, :-1])
    incidence += np.bincount(rows.ravel(), minlength=V)
    scanned += len(rows)

    if saturated_at is None:
        for row in rows.tolist():
            mask = sum(map(bits.__getitem__, row))  # distinct bits
            for v in row:
                closed[v] |= mask
        if all(mask == full for mask in closed):
            saturated_at = scanned
    if batch in (1, 4, 16, 64, 720):
        trend.append((scanned, sum((m & ~bits[v]).bit_count()
                                   for v, m in enumerate(closed)) // 2))

assert scanned == weight.sum() == 1814400
assert np.array_equal(incidence, 45 * weight)
active = [v for v in range(V) if weight[v]]
assert all(closed[v] & bits[v] for v in active)
edges = trend[-1][1]
print("odd rows, distinct signatures per row, even permutations:", scanned, 45, int(weight.sum()))
print("fiber size histogram (size, number of signatures):",
      sorted(Counter(map(int, weight)).items()))
print("cumulative (odd rows, distinct conflict edges):", trend)
print("complete graph certified by row-prefix length:", saturated_at)
print("edges, possible edges:", edges, V * (V - 1) // 2)
print("weights SHA256, signature order 000..aaa, uint32 little-endian:",
      sha256(weight.astype("<u4").tobytes()).hexdigest())

# Partition the signatures into conflict cliques. Any independent set
# takes at most one signature from each, giving an integer weight bound.
cliques = []
order = sorted(active, key=lambda v: (-int(weight[v]), v))
for v in order:
    for i, mask in enumerate(cliques):
        if (closed[v] & mask) == mask:
            cliques[i] |= bits[v]
            break
    else:
        cliques.append(bits[v])
bound = sum(max(int(weight[v]) for v in active if mask & bits[v]) for mask in cliques)
print("conflict clique cover sizes:", [m.bit_count() for m in cliques])
print("certified independent weight upper bound, target:", bound, 40320)
v = order[0]
print("largest single fiber (signature, weight):", decode(v), int(weight[v]))
if bound == int(weight[v]):
    print("exact maximum independent weight:", bound)
```
