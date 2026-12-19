```python
from itertools import permutations, combinations
from collections import Counter

V = range(6)
edges = list(combinations(V, 2))

def cycles(p):
    seen, out = set(), []
    for i in V:
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = p[i]
            out.append(tuple(c))
    return tuple(out)

F, arcs, reverse_arcs = [], [], []
for p in permutations(V):
    if any(p[p[i]] == i for i in V):  # excludes both 1- and 2-cycles
        continue
    inv = tuple(p.index(i) for i in V)
    if p > inv:                       # reverse all cycles together
        continue
    F.append(p)
    arcs.append(set(enumerate(p)))
    reverse_arcs.append(set(enumerate(inv)))

types = Counter(tuple(map(len, cycles(p))) for p in F)
assert types == {(6,): 60, (3, 3): 20}
n = len(F)
later = [0] * n
for i, j in combinations(range(n), 2):
    agree = len(arcs[i] & arcs[j])
    disagree = len(arcs[i] & reverse_arcs[j])
    if agree == disagree == 1:
        later[i] |= 1 << j

counts = Counter()
best = ()
def visit(prefix, candidates):
    global best
    counts[len(prefix)] += 1
    if len(prefix) > len(best):
        best = prefix
    while candidates:
        bit = candidates & -candidates
        candidates ^= bit
        i = bit.bit_length() - 1
        visit(prefix + (i,), candidates & later[i])

visit((), (1 << n) - 1)
print("Factor types:", dict(types))
print("Clique counts by size, including empty:", sorted(counts.items()))
print("Maximum clique size:", len(best))
print("One maximum clique, cycles on 0..5:", [cycles(F[i]) for i in best])

if len(best) >= 10:
    import numpy as np
    chosen = best[:10]
    W = np.zeros((16, 16), dtype=int)
    W[0, :6] = 1
    for r, (u, v) in enumerate(edges, 1):
        W[r, u], W[r, v] = 1, -1
        for c, i in enumerate(chosen, 6):
            W[r, c] = int(F[i][u] == v) - int(F[i][v] == u)
    B = abs(W)
    I = np.eye(16, dtype=int)
    assert np.array_equal(W.T @ W, 6 * I)
    assert np.array_equal(B.T @ B, 4 * I + 2 * np.ones_like(I))
    swap = np.array([[0, 1], [1, 0]])
    A = np.kron(W == 1, np.eye(2, dtype=int)) + np.kron(W == -1, swap)
    P = np.kron(I, swap)
    target = 5 * np.eye(32, dtype=int) + np.ones((32, 32), dtype=int) - P
    assert (A.sum(axis=0) == 6).all() and (A.sum(axis=1) == 6).all()
    assert np.array_equal(A @ A.T, target) and np.array_equal(A.T @ A, target)
    print("Verified s=5 certificate, directed factors:", [cycles(F[i]) for i in chosen])
```
