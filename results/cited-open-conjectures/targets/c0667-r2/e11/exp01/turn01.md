```python
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"

import time
from itertools import groupby
import networkx as nx
import numpy as np

start = time.monotonic()
K = 36
S = 1 << K

def above(parent, a, k):
    # Negative inertia of a*I - 2**k*A, eliminating children before parents.
    # The current pivot is num[j]/den[j]. No division or rounding is used.
    n = len(parent)
    num, den = [a] * n, [1] * n
    neg = 0
    for j in range(n - 1, 0, -1):
        u, v = num[j], den[j]
        neg += (u < 0) != (v < 0)
        p = parent[j]
        num[p] = num[p] * u - ((den[p] * v) << (2*k))
        den[p] *= u
    return neg + ((num[0] < 0) != (den[0] < 0))

comet = [-1] + list(range(15)) + [0]*5 + [15]*5
cc = [above(comet, a, 15) for a in (81919, 81920, 81921)]
assert cc == [2, 1, 0]
print("C(5,16): counts above (81919,81920,81921)/32768 =", cc, flush=True)

def layout(T):
    # The odd-order contracted tree has a unique centroid (distance-sum minimizer).
    c = min(T, key=lambda x: sum(nx.single_source_shortest_path_length(T, x).values()))
    def shape(v, p):
        return tuple(sorted(shape(w, v) for w in T[v] if w != p))
    parent, groups = [], []
    def visit(h, p):
        i = len(parent)
        parent.append(p)
        for _, group in groupby(h):
            offsets = []
            for child in group:
                j = len(parent)
                visit(child, i)
                offsets.append(j - 1)
                width = len(parent) - j
            if len(offsets) > 1:
                groups.append((offsets, width))
    visit(shape(c, -1), -1)
    return parent, groups

def representatives(groups):
    # Bit i-1 orients the edge into preorder vertex i. Equal underlying
    # child shapes can be permuted; each child's entire bit block travels with it.
    v = np.arange(4096, dtype=np.int32)
    for offsets, width in groups:
        m = (1 << width) - 1
        blocks = np.sort(np.stack([(v >> j) & m for j in offsets]), axis=0)
        v &= 4095 ^ sum(m << j for j in offsets)
        for j, b in zip(offsets, blocks):
            v |= b << j
    # Swapping the two colors complements all bits, not individual bits.
    reps, sizes = np.unique(np.minimum(v[:2048], v[::-1][:2048]), return_counts=True)
    return reps, 2*sizes

tot_class = eligible = raw_eligible = certified = 0
best = []
by_degree = {}

for nt, T in enumerate(nx.nonisomorphic_trees(13), 1):
    p, groups = layout(T)
    masks, weights = representatives(groups)
    assert int(weights.sum()) == 4096
    m = len(masks)
    tot_class += m
    B = np.zeros((m, 13, 13))
    diag = np.arange(13)
    B[:, diag, diag] = 1
    # In the elimination ordering, 2*i is the parent-facing endpoint of pair i,
    # and 2*i+1 is its mate. At the root, put the black endpoint first.
    face = np.zeros((m, 13), dtype=np.int8)
    P = np.empty((m, 26), dtype=np.int8)
    P[:, 0] = -1
    P[:, 1::2] = 2*diag
    for i in range(1, 13):
        b = (masks >> (i-1)) & 1
        j = p[i]
        B[:, j, i] = 1-b
        B[:, i, j] = b
        face[:, i] = 1-b
        P[:, 2*i] = 2*j + (b != face[:, j])
    degree = np.maximum(B.sum(axis=1).max(axis=1), B.sum(axis=2).max(axis=1)).astype(int)
    take = degree >= 4
    raw_eligible += int(weights[take].sum())
    eligible += int(take.sum())
    if np.any(take):
        masks, degree = masks[take], degree[take]
        parents = P[take].tolist()
        # Singular values ONLY propose dyadics. All gap bounds below are checked
        # on the integer adjacency matrix of the expanded tree by exact inertia.
        sv = np.linalg.svd(B[take], compute_uv=False)[:, :2]
        center = 2*np.floor(sv*(S//2)).astype(np.int64) + 1
        L, U = center[:, 0]-2, center[:, 1]+2
        lower = L-U
        for par, a, b in zip(parents, L.tolist(), U.tolist()):
            if above(par, a, K) != 1 or above(par, b, K) != 1:
                raise ArithmeticError(("uncertified shifts", nt, par, a, b))
        certified += len(parents)
        for d in np.unique(degree):
            cnt, old = by_degree.get(int(d), (0, 10*S))
            ix = degree == d
            by_degree[int(d)] = (cnt + int(ix.sum()), min(old, int(lower[ix].min())))
        for j in np.argsort(lower)[:3]:
            best.append((int(lower[j]), tuple(p), int(masks[j]), int(L[j]),
                         int(U[j]), tuple(parents[j]), int(degree[j])))
        best = sorted(best)[:3]
    if nt % 200 == 0:
        print("progress", nt, "shapes;", certified, "exact checks (trees);",
              round(time.monotonic()-start, 1), "seconds", flush=True)

assert nt == 1301 and certified == eligible
print("shapes, raw orientations, raw eligible, classes, eligible classes, certified:",
      nt, nt*4096, raw_eligible, tot_class, eligible, certified)
print("degree: (class count, smallest certified lower numerator at scale 2^36)",
      sorted(by_degree.items()))
for low, p, mask, L, U, par, d in best:
    shifts = (U-4, U, L, L+4)
    counts = [above(par, a, K) for a in shifts]
    assert counts[0] >= 2 and counts[1:] == [1, 1, 0]
    print("finalist: degree", d, "contracted parents", p, "mask", mask,
          "shifts", shifts, "counts", counts, "strict scaled gap", (low, low+8))
print("threshold numerator", S//16384, "all eligible above threshold:",
      best[0][0] >= S//16384, "unique class minimum:", best[0][0]+8 <= best[1][0])
```
