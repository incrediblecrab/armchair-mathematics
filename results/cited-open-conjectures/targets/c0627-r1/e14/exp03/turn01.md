```python
import itertools
from collections import defaultdict
import numpy as np

# At q=3d with 3|d, work in blocks of h=d/3 identical terms.
# A 36-block witness modulo 9 lifts to a 4q-term witness modulo q.
# Ten caps <=3d-1 of total 24d-4 give divided caps <=8 of total
# >= ceil((72h-4-10(h-1))/h) >=63. Test ALL such cap placements.
V = [(0, 0), (1, 0), (0, 1)]
cells = list(itertools.product(range(3), repeat=2))
P = np.array(list(itertools.product(range(9), repeat=5)), dtype=np.int16)
L = P.sum(axis=1)
Ptuples = [tuple(map(int, row)) for row in P]

def columns(split):
    A = []
    for i, j in cells:
        col = list(V[i] + V[j])
        col[(i + 2*j) % 4] += 3
        A.append(col)
    A.append(A[split].copy())
    A[-1][3] += 3
    return np.array(A, dtype=np.int16).T

def profiles(A, length):
    weights = np.array([1, 9, 81, 729], dtype=np.int64)
    left = ((P @ A[:, :5].T) % 9) @ weights
    right = (-(P @ A[:, 5:].T) % 9) @ weights
    tab = defaultdict(list)
    for k in np.flatnonzero(L <= length):
        tab[int(6561*L[k] + left[k])].append(Ptuples[k])
    out = []
    for k in np.flatnonzero(L <= length):
        key = int(6561*(length-L[k]) + right[k])
        out.extend(x + Ptuples[k] for x in tab.get(key, ()))
    W = np.array(out, dtype=np.uint8).reshape(-1, 10)
    assert np.all(W.sum(axis=1) == length)
    assert not np.any((W.astype(np.int32) @ A.T) % 9)
    return W

def uncovered(W, budget=17):
    # Enumerate positive deficits 8-cap in descending order, breaking
    # ties by index. Close a subtree if one witness fits even its
    # coordinatewise lower bound. Return an explicit hole if one exists.
    masks = [[int.from_bytes(np.packbits(W[:,i] <= c, bitorder='little'),
                             'little') for c in range(9)] for i in range(10)]
    caps = [8]*10
    nodes = 0
    def visit(ids, room, last, last_i, active):
        nonlocal nodes
        nodes += 1
        if not active:
            return tuple(caps)
        z = min(room, last)
        common = active
        for i in ids:
            common &= masks[i][8-z]
        if common:
            return None
        for v in range(z, 0, -1):
            for i in ids:
                if v == last and i <= last_i:
                    continue
                caps[i] = 8-v
                hole = visit(tuple(j for j in ids if j != i), room-v,
                             v, i, active & masks[i][8-v])
                caps[i] = 8
                if hole is not None:
                    return hole
        return None
    hole = visit(tuple(range(10)), budget, 8, -1, (1 << len(W))-1)
    if hole is not None:
        assert sum(hole) >= 80-budget and not np.any(np.all(W <= hole, axis=1))
    return hole, nodes

for split in range(9):
    A = columns(split)
    W = profiles(A, 36)
    hole, nodes = uncovered(W)
    print("split", cells[split], "length-36 profiles", len(W),
          "cover nodes", nodes, "uncovered caps", hole, flush=True)
    if hole is not None:
        U = profiles(A, 9)
        hole2, nodes2 = uncovered(np.concatenate((U, W)))
        print("  length-9 profiles", len(U), "joint cover nodes", nodes2,
              "uncovered by both", hole2, flush=True)
```
