```python
from collections import Counter
from hashlib import sha256
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n, d, k, p = 12, 5, 6, 1009
V = (1 << n) - 1
layer = [[x for x in range(V + 1) if x.bit_count() == r] for r in range(n + 1)]
D, A = layer[d], layer[k]
P, Q = 63, V ^ 63
L = 1 | (15 << 6)
H = V ^ L
M = [a for a in A if (a == Q or (a & P).bit_count() > 3 or
                       ((a & P).bit_count() == 3 and a & 1))
     and a & L != L and a & H != a]
F = set(M) | {L, H}
mset = set(M)
ordered = M + [a for a in A if a not in mset]

def incidence(small, large):
    x = np.asarray(small, dtype=np.int64)[:, None]
    y = np.asarray(large, dtype=np.int64)[None, :]
    return (x & y) == x

def pivot_minor(matrix):
    # Residue of the integer determinant, with rows in input order
    # and columns in pivot order. Nonzero proves nonsingularity over Q.
    a = matrix.astype(np.int64)
    r, det, cols = 0, 1, []
    for j in range(a.shape[1]):
        hits = np.flatnonzero(a[r:, j])
        if not len(hits):
            continue
        i = r + int(hits[0])
        if i != r:
            a[[i, r]] = a[[r, i]]
            det = -det
        v = int(a[r, j])
        det = det * v % p
        rows = np.flatnonzero(a[r+1:, j]) + r + 1
        if len(rows):
            factors = a[rows, j] * pow(v, -1, p) % p
            a[rows, j:] = (a[rows, j:] - factors[:, None] * a[r, j:]) % p
        cols.append(j)
        r += 1
        if r == len(a):
            break
    return cols, det

cols, det_w = pivot_minor(incidence(D, ordered))
K = [ordered[j] for j in cols]
assert len(K) == len(D) and mset <= set(K)
upper = [V ^ x for x in D]
ucols, det_u = pivot_minor(incidence(K, upper).T)
assert len(ucols) == len(D) and det_w and det_u
print("M, K, added:", len(M), len(K), len(K)-len(M))
print("ordered K sha256 (2-byte little-endian masks):",
      sha256(b''.join(x.to_bytes(2, 'little') for x in K)).hexdigest())
print("lower and upper integer determinants modulo", p, ":", det_w, det_u)

succ, pred = {}, {}
def match(rows, columns, downward=False):
    edges = incidence(columns, rows).T if downward else incidence(rows, columns)
    mate = maximum_bipartite_matching(csr_matrix(edges), perm_type="column")
    assert len(mate) == len(rows) and min(mate) >= 0 and len(set(mate)) == len(rows)
    for i, j in enumerate(mate):
        x, y = rows[i], columns[j]
        if downward:
            x, y = y, x
        assert x != y and x & y == x and x not in succ and y not in pred
        succ[x], pred[y] = y, x

match(D, K)
match(K, upper)
for r in range(d):
    match(layer[r], layer[r+1])
for r in range(n, n-d, -1):
    match(layer[r], layer[r-1], downward=True)

host = {x for x in range(V+1) if x.bit_count() != k} | set(K)
chains = []
for start in sorted(host - pred.keys()):
    chain = [start]
    while chain[-1] in succ:
        chain.append(succ[chain[-1]])
    chains.append(chain)
flat = [x for c in chains for x in c]
assert len(chains) == len(D) and len(flat) == len(set(flat)) and set(flat) == host
assert F <= host and all(sum(x in F for x in c) <= 1 for c in chains)
print("chains, covered vertices, uncovered vertices:", len(chains), len(flat), V+1-len(flat))
print("members of mixed family per chain:", sorted(Counter(sum(x in F for x in c) for c in chains).items()))
print("covered by rank:", [len(host.intersection(v)) for v in layer])
print("complete 5-layer: size and direct shattered counts at ranks 5,6:", len(D),
      [sum(len({x & s for x in D}) == 1 << r for s in layer[r]) for r in (5, 6)])
```
