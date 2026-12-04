```python
from itertools import combinations, product
import numpy as np

g = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
words = [0]
for i in range(12):
    words += [w ^ (g << i) for w in words]
octads = [w | ((w.bit_count() & 1) << 23) for w in words
          if w.bit_count() in (7, 8)]
H = sorted(w ^ 1 ^ (1 << 23) for w in octads if w & 1 and w >> 23)
n = len(H)
assert len(set(words)) == 4096 and len(octads) == 759 and n == 77
G = np.array([[int(not (a & b)) for b in H] for a in H], dtype=np.int64)
I = np.eye(n, dtype=np.int64)
C = 2*I + G
assert np.all(G.sum(axis=1) == 16) and np.array_equal(C @ C.T, 16*I + 4)
print("Octads, hexads, edges:", len(octads), n, G.sum()//2)
print("Collapsed Gram: 16I + 4J")

def double(h):
    return sum(1 << ((2*i) % 23) for i in range(1, 23) if h & (1 << i))

p = [H.index(double(h)) for h in H]
assert np.array_equal(G[np.ix_(p, p)], G)
seen, edge_var, nonedges = set(), {}, []
d = 0
for i, j in combinations(range(n), 2):
    if (i, j) in seen:
        continue
    a, b = i, j
    if not G[i, j]:
        nonedges.append((i, j))
    for _ in range(11):
        key = tuple(sorted((a, b)))
        assert key not in seen
        seen.add(key)
        if G[i, j]:
            edge_var[a, b] = (d, 1, 0)
            edge_var[b, a] = (d, -1, 3)
        a, b = p[a], p[b]
    assert (a, b) == (i, j)
    d += int(G[i, j])
m = len(nonedges)
assert (d, m) == (56, 210)

# Each nonedge requires sum_c (x_ic - x_jc) = 2 mod 4.
M = np.zeros((m, d), dtype=np.int64)
rhs = np.full(m, 2, dtype=np.int64)
for r, (i, j) in enumerate(nonedges):
    common = np.flatnonzero(G[i] * G[j])
    assert len(common) == 4
    for c in common:
        for a, sign in ((i, 1), (j, -1)):
            k, slope, const = edge_var[a, c]
            M[r, k] += sign*slope
            rhs[r] -= sign*const

# Eliminate unit pivots first, then 2-pivots; retain row combinations.
U = np.column_stack((M, rhs, np.eye(m, dtype=np.int64))) % 4
r = 0
counts = []
for unit in (True, False):
    start = r
    while r < m:
        sub = U[r:, :d]
        pivots = np.argwhere((sub % 2 == 1) if unit else (sub == 2))
        if not len(pivots):
            break
        off, j = pivots[0]
        U[[r, r+off]] = U[[r+off, r]]
        if unit:
            U[r] = U[r] * U[r, j] % 4
        factors = U[r+1:, j].copy()
        if not unit:
            factors //= 2
        U[r+1:] = (U[r+1:] - factors[:, None]*U[r]) % 4
        r += 1
    counts.append(r - start)

bad = []
for row in U[counts[0]:]:
    mult = 2 if np.any(row[:d]) else 1
    if mult*row[d] % 4:
        w = mult*row[d+1:] % 4
        assert np.all(w @ M % 4 == 0) and w @ rhs % 4 != 0
        bad.append(w)
print("Z/4 sum filter: equations, variables, unit pivots, 2-pivots:",
      m, d, *counts)
if bad:
    w = min(bad, key=np.count_nonzero)
    print("Inconsistent: weighted sum gives 0 =", int(w @ rhs % 4), "mod 4")
    print("Nonzero weights (lexicographic nonedge-orbit index, weight):",
          [(int(i), int(w[i])) for i in np.flatnonzero(w)])
else:
    print("Offsets surviving the sum filter:", 4**(d-r) * 2**counts[1])

# Full incidence condition, without imposing the order-11 symmetry.
T = [np.roll(np.eye(4, dtype=np.int64), x, axis=1) for x in range(4)]
q = np.array([1, -1, 1, -1])
adj = [(x, y) for x, y in product(range(4), repeat=2)
       if np.all((T[0]+T[1]) @ T[y].T + T[x] @ (T[0]+T[1]).T == 1)]
assert set(adj) == {(x, (3-x) % 4) for x in range(4)}
assert all(np.array_equal(T[x] @ q, (-1)**x*q) for x in range(4))
assert np.all((T[0]+T[1]) @ q == 0)
assert all((-1)**x == -(-1)**y for x, y in adj)

E = np.kron(I, q[:, None])
P = np.kron(I, T[2])
target = 17*np.eye(4*n, dtype=np.int64) + 1 - P
assert np.array_equal(target @ E, 16*E)
print("Allowed adjacent offsets:", adj)
print("Alternating-sheet block S is skew-symmetric of order", n)
print("Required Gram on that block: 16I; determinant = 2^", 4*n, sep="")
print("Actual Gram determinant = 0 since det(S) = (-1)^77 det(S).")
```
