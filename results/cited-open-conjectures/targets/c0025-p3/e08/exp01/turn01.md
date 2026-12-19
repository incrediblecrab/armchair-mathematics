```python
from fractions import Fraction
from random import Random
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Construct the McLaughlin graph from the weight-7 words of the binary Golay code.
poly = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
code = [0]
for i in range(12):
    code += [w ^ (poly << i) for w in code]
blocks = sorted(w for w in code if w.bit_count() == 7)
assert len(blocks) == 253
distinguished = 1 << 22

def adjacent(i, j):
    if i < 22:
        if j < 22:
            return False
        b = blocks[j - 22]
        return bool(b & (1 << i)) != bool(b & distinguished)
    a, b = blocks[i - 22], blocks[j - 22]
    return (a & b).bit_count() == (3 if (a ^ b) & distinguished else 1)

n = 275
adj = [0] * n
for j in range(n):
    for i in range(j):
        if adjacent(i, j):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
assert all(a.bit_count() == 112 for a in adj)
assert all((adj[i] & adj[j]).bit_count() == (30 if adj[i] >> j & 1 else 56)
           for j in range(n) for i in range(j))
omega = [i for i in range(1, n) if not (adj[0] >> i & 1)]
assert len(omega) == 162
label = {v: i for i, v in enumerate(omega)}
rng = Random(224)

# Find graph automorphisms fixing vertex 0 by paired partition refinement.
def iso(cells, pending):
    while pending:
        a, b = pending.pop()
        refined = []
        for s, t in cells:
            x, y = s & adj[a], t & adj[b]
            if x.bit_count() != y.bit_count():
                return None
            if x == 0 or x == s:
                refined.append((s, t))
                continue
            for u, v in ((x, y), (s ^ x, t ^ y)):
                refined.append((u, v))
                if u.bit_count() == 1:
                    pending.append((u.bit_length() - 1, v.bit_length() - 1))
        cells = refined
    k = min((i for i, (s, _) in enumerate(cells) if s.bit_count() > 1),
            key=lambda i: cells[i][0].bit_count(), default=None)
    if k is None:
        p = [0] * n
        for s, t in cells:
            p[s.bit_length() - 1] = t.bit_length() - 1
        return p
    s, t = cells[k]
    u = s & -s
    choices = []
    remaining = t
    while remaining:
        v = remaining & -remaining
        choices.append(v)
        remaining ^= v
    rng.shuffle(choices)
    rest = cells[:k] + cells[k+1:]
    for v in choices:
        todo = [(u.bit_length() - 1, v.bit_length() - 1)]
        if (s ^ u).bit_count() == 1:
            todo.append(((s ^ u).bit_length() - 1, (t ^ v).bit_length() - 1))
        p = iso(rest + [(u, v), (s ^ u, t ^ v)], todo)
        if p is not None:
            return p
    return None

def automorphism():
    tail = (1 << n) - 2
    p = iso([(1, 1), (tail, tail)], [(0, 0)])
    assert p[0] == 0 and len(set(p)) == n
    assert all(((adj[i] >> j) ^ (adj[p[i]] >> p[j])) & 1 == 0
               for j in range(n) for i in range(j))
    return Permutation([label[p[v]] for v in omega])

# Aut(graph)/McL has order 2, so every commutator below lies in McL_0.
N = 3265920
gens = []
for _ in range(30):
    a, b = automorphism(), automorphism()
    c = a * b * ~a * ~b
    if not gens or not G.contains(c):
        gens.append(c)
        G = PermutationGroup(gens)
        print("generated order:", G.order(), flush=True)
        if G.order() == N:
            break
assert G.order() == N and G.is_transitive()
print("generators on 0..161:", [bytes(g.array_form).hex() for g in gens], flush=True)

# Write every g uniquely as t_j h, where t_j sends the first base point
# to j. Enumerate the stabilizer H and identify its elements by base images.
B = np.array(G.base, dtype=int)
trans = G.basic_transversals
def arr(p):
    return np.asarray(p.array_form, dtype=np.uint8)

T = np.stack([arr(trans[0][j]) for j in range(162)])
Ti = np.argsort(T, axis=1).astype(np.uint8)
H = np.arange(162, dtype=np.uint8)[None, :]
for level in reversed(trans[1:]):
    H = np.concatenate([arr(p)[H] for p in level.values()])
assert len(H) == 20160 and len(B) - 1 <= 8

def keys(images):
    v = np.zeros(len(images), dtype=np.uint64)
    for col in images.T:
        v = (v << 8) | col.astype(np.uint64)
    return v

H = H[np.argsort(keys(H[:, B[1:]]))]
hk = keys(H[:, B[1:]])
assert np.all(hk[1:] > hk[:-1])
Hi = np.argsort(H, axis=1).astype(np.uint8)
seen = np.zeros((162, len(H)), dtype=bool)
rows = []
total = 0

while total < N:
    j, i = np.unravel_index(seen.argmin(), seen.shape)
    x = T[j][H[i]]
    fixed = int(np.count_nonzero(x == np.arange(162)))
    order = int(Permutation(x.tolist()).order())
    # First conjugate by H, then by each t_j. Base images distinguish
    # permutations, including distinct classes with identical cycle shape.
    K = np.take_along_axis(H, x[Hi], axis=1)
    K = K[np.unique(K[:, B], axis=0, return_index=True)[1]]
    for t, ti in zip(T, Ti):
        y = t[K[:, ti[B]]]
        jcol = y[:, 0]
        k = keys(Ti[jcol[:, None], y[:, 1:]])
        idx = np.searchsorted(hk, k)
        assert np.array_equal(hk[idx], k)
        seen[jcol, idx] = True
    new_total = int(seen.sum())
    assert new_total > total and N % (new_total - total) == 0
    rows.append((order, fixed, new_total - total))
    total = new_total

print("(element order, fixed points, class size):", sorted(rows))
assert sum(f*s for _, f, s in rows) == N
print("rank:", Fraction(sum(f*f*s for _, f, s in rows), N))
print("order-5 and order-7 coverage:",
      Fraction(sum(s for o, f, s in rows if o in (5, 7) and f), N))
D = sum(s for _, f, s in rows if f == 0)
print("D:", D, "delta:", Fraction(D, N), "325D - 89|G|:", 325*D - 89*N)
```
