```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

V = tuple(range(18))
FULL = (1 << 18) - 1
layers = ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))
labels = [(i, j, d) for i, j in layers for d in range(int(i == j), 4)]
reps = [(6*i, 6*j+d) for i, j, d in labels]
flag = [[0]*18 for _ in V]
sizes = [0]*21
pairs = list(combinations(V, 2))
for u, v in pairs:
    i, a = divmod(u, 6)
    j, b = divmod(v, 6)
    d = abs(a-b)
    r = labels.index((i, j, min(d, 6-d)))
    flag[u][v] = flag[v][u] = 1 << r
    sizes[r] += 1
assert len(labels) == 21 and sum(sizes) == 153
assert all(flag[u][v] == 1 << r for r, (u, v) in enumerate(reps))

N = 1 << 21
edges = np.zeros(N, dtype=np.uint8)
for r, size in enumerate(sizes):
    t = 1 << r
    edges[t:2*t] = edges[:t] + size
allowed = edges < 87
budget_counts = np.bincount(edges[allowed], minlength=154)
print("All masks:", N, "under benchmark:", int(allowed.sum()), flush=True)
# A universal vertex forces its whole layer to be universal, costing >=87.

# For a missing representative xy, each possible common five-clique gives
# a mask of required edge orbits. Take their exact upward closure.
for r, (x, y) in enumerate(reps):
    closure = np.zeros(N, dtype=np.bool_)
    for C in combinations([v for v in V if v not in (x, y)], 5):
        need = 0
        for v in C:
            need |= flag[x][v] | flag[y][v]
        for u, v in combinations(C, 2):
            need |= flag[u][v]
        if not (need & (1 << r)):
            closure[need] = True
    for bit in range(21):
        cube = closure.reshape(-1, 2, 1 << bit)
        cube[:, 1, :] |= cube[:, 0, :]
    closure.reshape(-1, 2, 1 << r)[:, 1, :] = True  # xy already present
    allowed &= closure
survivors = list(map(int, np.flatnonzero(allowed)))
common_counts = Counter(int(edges[m]) for m in survivors)
print("Common-K5 survivors:", len(survivors), sorted(common_counts.items()), flush=True)

def adjacency(m):
    A = [0]*18
    for u, v in pairs:
        if m & flag[u][v]:
            A[u] |= 1 << v
            A[v] |= 1 << u
    return A

def add(A, u, v):
    assert not (A[u] >> v & 1)
    B = A.copy()
    B[u] |= 1 << v
    B[v] |= 1 << u
    return B

def witness(A):
    failed_paths = set()

    def walk(choices, unused, left):
        while choices:
            b = choices & -choices
            choices ^= b
            v = b.bit_length()-1
            if left == 1:
                return (v,)
            rest = unused ^ b
            p = walk(rest & A[v], rest, left-1)
            if p is not None:
                return (v,) + p
        return None

    def centers(choices, common, C, left):
        if common.bit_count() < 6 + left:
            return None
        if not left:
            if common not in failed_paths:
                p = walk(common, common, 6)
                if p is not None:
                    return C, p
                failed_paths.add(common)
            return None
        while choices.bit_count() >= left:
            b = choices & -choices
            choices ^= b
            v = b.bit_length()-1
            w = centers(choices & A[v], common & A[v], C+(v,), left-1)
            if w is not None:
                return w
        return None

    eligible = sum(1 << v for v in V if A[v].bit_count() >= 10)
    return centers(eligible, FULL, (), 5)

def required_edges(w):
    C, P = w
    assert len(C) == 5 and len(P) == 6 and len(set(C+P)) == 11
    return {tuple(sorted(e)) for e in
            (*combinations(C, 2), *product(C, P), *zip(P, P[1:]))}

def verify(A, w):
    req = required_edges(w)
    assert all(A[u] >> v & 1 for u, v in req)
    return req

# Positive control: K5 joined to the 13-vertex three-branch tree.
control = [0]*18
control_pairs = [(u, v) for u, v in pairs if u < 5]
for j in range(3):
    control_pairs.append((5, 6+j))
    control_pairs.extend((6+j, 9+3*j+t) for t in range(3))
for u, v in control_pairs:
    control[u] |= 1 << v
    control[v] |= 1 << u
assert len(control_pairs) == 87 and witness(control) is None
for u, v in pairs:
    if not (control[u] >> v & 1):
        B = add(control, u, v)
        w = witness(B)
        assert w is not None and (u, v) in verify(B, w)

# Group equivalent masks only after the common-clique counts are recorded.
transforms = []
for pi in permutations(range(3)):
    for b, c in product((0, 3), repeat=2):
        shift = (0, b, c)
        g = [6*pi[v//6] + (v%6 + shift[v//6])%6 for v in V]
        transforms.append([flag[g[u]][g[v]] for u, v in reps])

seen = set()
free = Counter()
wins = Counter()
failed_edge_hist = Counter()
tested_classes = 0
best = None
winning_certificate = None
for m in survivors:
    if m in seen:
        continue
    bits = [i for i in range(21) if m >> i & 1]
    orbit = {sum(tr[i] for i in bits) for tr in transforms}
    assert m in orbit and seen.isdisjoint(orbit) and all(allowed[t] for t in orbit)
    seen.update(orbit)
    tested_classes += 1
    weight = len(orbit)
    e = int(edges[m])
    A = adjacency(m)
    assert sum(a.bit_count() for a in A) == 2*e
    assert max(a.bit_count() for a in A) < 17
    w = witness(A)
    if w is not None:
        verify(A, w)
        continue
    free[e] += weight
    repairs, failures = {}, []
    for r, (u, v) in enumerate(reps):
        if m >> r & 1:
            continue
        B = add(A, u, v)  # add this one edge, not its orbit
        w = witness(B)
        if w is None:
            failures.append(r)
        else:
            assert (u, v) in verify(B, w)
            repairs[r] = w
    nf = sum(sizes[r] for r in failures)
    failed_edge_hist[nf] += weight
    score = (nf, len(failures), m)
    if best is None or score < best[0]:
        best = (score, e, tuple(labels[r] for r in failures), len(repairs))
    if not failures:
        wins[e] += weight
        if winning_certificate is None:
            winning_certificate = (m, e, [labels[i] for i in bits],
                                   [(reps[r], w) for r, w in repairs.items()])

assert len(seen) == len(survivors)
print("Completed masks:", N, "exact witness-search classes:", tested_classes)
print("edges | budget masks | common-K5 | target-free among survivors | saturated")
for e in sorted(set(common_counts) | {75, 78, 81, 84}):
    print(e, int(budget_counts[e]), common_counts[e], free[e], wins[e], sep=" | ")
print("Failed individual additions : target-free survivor masks", sorted(failed_edge_hist.items()))
print("Best ((failed edges, failed orbits, mask), edges, failed orbit labels, repaired orbits):", best)
print("Winning certificate (vertices numbered 6*i+j):", winning_certificate)
```
