```python
import numpy as np

# 2 = w, 3 = w+1, w^2 = w+1; addition is XOR.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
mul = np.array(M, dtype=np.uint8)
sq = np.diag(mul)
powers = 3 ** np.arange(11, -1, -1, dtype=np.int64)

def path(weights):
    # Columns 0,...,12 are coefficients. No path used here exceeds degree 12.
    prev = np.zeros((len(weights), 13), dtype=np.uint8)
    prev[:, 0] = 1
    older = prev
    for w in weights.T:
        new = prev.copy()
        new[:, 1:] ^= mul[w[:, None], older[:, :-1]]
        older, prev = prev, new
    return prev

counts = np.zeros(13, dtype=np.int64)
hits = []
for start in range(0, 3**12, 8192):
    ids = np.arange(start, min(start + 8192, 3**12), dtype=np.int64)
    half = (1 + (ids[:, None] // powers) % 3).astype(np.uint8)
    e = np.column_stack((np.ones(len(ids), dtype=np.uint8), half, sq[half[:, ::-1]]))
    poly = path(e[:, 1:])                         # edge 0 absent
    poly[:, 1:] ^= path(e[:, 2:-1])[:, :-1]     # edge 0 present, weight 1
    assert np.all(poly[:, 0] == 1) and np.all(poly <= 1)
    good = np.ones(len(ids), dtype=bool)
    counts[0] += len(ids)
    for j in range(1, 13):
        good &= poly[:, j] == 0
        counts[j] += good.sum()
    hits.extend(tuple(map(int, row)) for row in e[good])

print("Survivors after S_1,...,S_j vanish, j=0,...,12:", counts.tolist())
assert counts[1] == 265720

def halfword(e):
    # Solve e_i h_i h_{i+1}=1 cyclically. In F4 each nonzero has a unique square root.
    choices = []
    inv = (0, 1, 3, 2)
    for first in (1, 2, 3):
        h = [first]
        for x in e:
            h.append(inv[M[x][h[-1]]])
        if h[-1] == first:
            choices.append(tuple(h[:-1]))
    assert len(choices) == 1
    return choices[0]

def rhs(i, l, r):
    return M[r[0]][l[i-2]] if i % 4 in (2, 3) else M[l[0]][r[i-2]]

def replay(h):
    l, r = [0]*47, [0]*47
    vertices = []
    for j, a in enumerate(h+h):
        side = j % 2                      # left first, even across the half boundary
        v, other = (l, r) if side == 0 else (r, l)
        v[0] ^= a
        for i in range(2, 47):
            v[i] = other[i] ^ rhs(i, l, r)
            if side == 0 and i == 2:
                l[1] = l[2]
        vertices.append((side, tuple(v)))
    assert not any(l) and not any(r)
    assert all(v[1] == (v[2] if side == 0 else 0) for side, v in vertices)
    residuals = []
    for j, (side, v) in enumerate(vertices):
        other_side, u = vertices[(j+1) % 50]
        assert other_side != side
        left, right = (v, u) if side == 0 else (u, v)
        residuals.extend(left[i] ^ right[i] ^ rhs(i, left, right) for i in range(2, 47))
    backtracks = sum(vertices[j] == vertices[(j+2) % 50] for j in range(50))
    result = (len(set(vertices)), backtracks, len(residuals), sum(x != 0 for x in residuals))
    assert result == (50, 0, 2250, 0)
    return result

if hits:
    witnesses = [(halfword(e), e) for e in hits]
    for h, e in witnesses:
        replay(h)
    h, e = min(witnesses, key=lambda pair: (
        sum(x != pair[0][i-1] for i, x in enumerate(pair[0])), pair[0]))
    print("Passing normalized reflected words replayed:", len(witnesses))
    print("Selected e_0,...,e_24:", e)
    print("Coordinate-0 increments: repeat this half twice:", h)
    print("Distinct tagged vertices, cyclic backtracks, residuals tested, nonzero:", replay(h))
    # Independent weighted adjacency power, W[i,i+1]=1, W[i+1,i]=e_i.
    B = np.eye(25, dtype=np.uint8)
    lower = np.roll(np.array(e, dtype=np.uint8), 1)[:, None]
    for j in range(25):
        B = np.roll(B, -1, axis=0) ^ mul[lower, np.roll(B, 1, axis=0)]
    print("Nonzero entries of W^25:", np.count_nonzero(B))
    assert not B.any()
else:
    print("No reflected witness; unrestricted SAT step needed.")
```
