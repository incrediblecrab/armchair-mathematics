```python
import itertools
import math
import tempfile
from pathlib import Path
from collections import Counter
import networkx as nx
import numpy as np

N = 3265920
work = Path(tempfile.mkdtemp(prefix="u43-", dir="."))
print("Workspace:", work, flush=True)

# Rows are the first six coordinates of sum-zero vectors in F_3^7.
# A projective matrix is encoded by six base-729 row codes, first row least significant.
p3 = 3 ** np.arange(6, dtype=np.int64)
p729 = 729 ** np.arange(6, dtype=np.int64)
V = ((np.arange(729)[:, None] // p3) % 3).astype(np.int16)
neg = ((-V % 3) @ p3).astype(np.int16)
add = (((V[:, None] + V) % 3) @ p3).astype(np.int16)
def pack(rows):
    rows = np.asarray(rows)
    rows = np.where((rows[..., 0] > neg[rows[..., 0]])[..., None], neg[rows], rows)
    return rows @ p729
def unpack(keys):
    return ((np.asarray(keys)[..., None] // p729) % 729).astype(np.int16)
def key(M):
    return int(pack((M % 3) @ p3))
def inv(M):
    A = np.column_stack((M, np.eye(6, dtype=np.int16))) % 3
    for j in range(6):
        i = j + int(np.flatnonzero(A[j:, j])[0])
        A[[i, j]] = A[[j, i]]
        A[j] = A[j] * A[j, j] % 3
        v = A[:, j].copy()
        v[j] = 0
        A = (A - v[:, None] * A[j]) % 3
    return A[:, 6:]
I = np.eye(6, dtype=np.int16)
B = np.column_stack((I, -np.ones(6, dtype=np.int16))) % 3
def refl(Y, v):
    return (Y + ((Y @ v) * int(v @ v) % 3)[:, None] * v) % 3
w = np.array([1,2,0,0,0,0,0], dtype=np.int16)
v = np.array([1,1,1,1,2,0,0], dtype=np.int16)
gens = [B[:, [1,2,3,4,5,6]], B[:, [1,2,0,3,4,5]], refl(refl(B,w),v)[:, :6]]
genkeys = [key(g) for g in gens]

# For each generator compute M -> g^-1 M g on projective matrices.
def conjugator(g):
    right = (((V @ g) % 3) @ p3).astype(np.int16)
    left = [[(j, int(a)) for j,a in enumerate(r) if a] for r in inv(g)]
    def step(rows):
        R = right[rows]
        S = neg[R]
        out = np.empty_like(R)
        for i, terms in enumerate(left):
            j,a = terms[0]
            x = (R if a == 1 else S)[:, j]
            for j,a in terms[1:]:
                x = add[x, (R if a == 1 else S)[:, j]]
            out[:, i] = x
        return pack(out)
    return step
conjs = [conjugator(g) for g in gens]
def orbit(k):
    seen = front = np.array([k], dtype=np.int64)
    while len(front):
        rows = unpack(front)
        nxt = np.unique(np.concatenate([op(rows) for op in conjs]))
        front = np.setdiff1d(nxt, seen, assume_unique=True)
        seen = np.union1d(seen, front)
    return seen

# Random words only supply seeds. Completeness is certified by disjoint orbit sizes summing to N.
rng = np.random.default_rng(433)
reps, orders, classes = [], [], []
known = np.empty(0, dtype=np.int64)
def record(M):
    global known
    k = key(M)
    i = np.searchsorted(known, k)
    if i < len(known) and known[i] == k:
        return
    C = orbit(k)
    assert not np.intersect1d(C, known, assume_unique=True).size
    assert N % len(C) == 0
    P = I.copy()
    for n in range(1, N+1):
        P = P @ M % 3
        if key(P) == key(I):
            break
    reps.append(k)
    orders.append(n)
    classes.append(C)
    known = np.union1d(known, C)
    print("class", len(reps)-1, "key", k, "order", n, "size", len(C),
          "cumulative", len(known), flush=True)

record(I)
pool = gens + [inv(g) for g in gens]
M = I.copy()
while len(known) < N:
    for j in rng.integers(len(pool), size=17):
        M = M @ pool[j] % 3
    P = M.copy()
    for j in range(1, 13):
        record(P)
        P = P @ M % 3
        if key(P) == key(I):
            break
assert len(known) == N
keys = np.concatenate(classes)
labels = np.repeat(np.arange(len(classes), dtype=np.uint8), [len(c) for c in classes])
sort = np.argsort(keys)
np.savez(work/"classes.npz", keys=keys[sort], labels=labels[sort],
         reps=reps, orders=orders, sizes=[len(c) for c in classes], gens=gens)

# Compute several geometric actions directly on representatives, including two frame actions.
Y7 = np.column_stack((V, -V.sum(axis=1) % 3))
projective = (np.arange(729) != 0) & (np.arange(729) < neg)
matrices = [V[unpack(k)] for k in reps]
def report(tag, degree, missed):
    D = sum(len(classes[i]) for i in missed)
    print(tag, "degree", degree, "D", D, "325D-89N", 325*D-89*N,
          "missed", [(i,orders[i],len(classes[i])) for i in missed], flush=True)

for norm in (0,1,2):
    ix = np.flatnonzero(projective & ((Y7*Y7).sum(axis=1) % 3 == norm))
    lookup = np.full(729, -1, dtype=int)
    lookup[ix] = lookup[neg[ix]] = np.arange(len(ix))
    perms = [lookup[((V[ix] @ M % 3) @ p3)] for M in matrices]
    assert all(len(set(p)) == len(ix) for p in perms)
    report("orthogonal points norm "+str(norm), len(ix),
           [i for i,p in enumerate(perms) if not np.any(p == np.arange(len(ix)))])
    adj = (Y7[ix] @ Y7[ix].T % 3) == 0
    np.fill_diagonal(adj, False)
    cliques = nx.find_cliques(nx.from_numpy_array(adj))
    objects = np.array([sorted(c) for c in cliques if len(c) == (4 if norm == 0 else 6)])
    assert len(objects) == (280 if norm == 0 else 567)
    missed = [i for i,p in enumerate(perms)
              if not np.any(np.all(np.sort(p[objects], axis=1) == objects, axis=1))]
    report("singular planes" if not norm else "orthogonal frames norm "+str(norm),
           len(objects), missed)

# Cosets of the explicit coordinate A7.
A7 = []
for pi in itertools.permutations(range(7)):
    if sum(pi[i]>pi[j] for i in range(7) for j in range(i+1,7)) % 2 == 0:
        A7.append(key(B[:, pi[:6]]))
assert len(set(A7)) == 2520
assert np.all(known[np.searchsorted(known,A7)] == A7)
hit = set(labels[sort[np.searchsorted(known,A7)]])
report("coordinate A7", N//2520, [i for i in range(len(classes)) if i not in hit])
```
