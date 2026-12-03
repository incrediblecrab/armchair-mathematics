```python
from itertools import product
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching as matching

# Labels 5*t+i, with types H1,H2,L1,L2. Block mask bits mean {0}, {+/-1}, {+/-2}.
diffs = [tuple(d for d in range(5) if m & (1 << min(d, 5-d))) for m in range(8)]
block = [[sum(1 << ((i+d) % 5) for d in ds) for i in range(5)] for ds in diffs]

def quadrants(rowdeg, coldeg):
    ans = []
    for q in product(range(8), repeat=4):
        a,b,c,d = (len(diffs[m]) for m in q)
        if (a+b,c+d) == rowdeg and (a+c,b+d) == coldeg:
            ans.append(q)
    return ans

HL = quadrants((6,5), (5,6))
LH = quadrants((5,6), (5,6))
assert len(HL) == len(LH) == 28

def matrix(a,b):
    types = ((1,0,a[0],a[1]), (1,1,a[2],a[3]),
             (b[0],b[1],1,0), (b[2],b[3],0,0))
    return [sum(block[m][i] << (5*j) for j,m in enumerate(t))
            for t in types for i in range(5)]

pc = np.zeros(1 << 20, dtype=np.uint8)
for j in range(20):
    n = 1 << j
    pc[n:2*n] = pc[:n] + 1

def unions(rows):
    a = np.empty(1 << len(rows), dtype=np.uint32)
    a[0] = 0
    for j,r in enumerate(rows):
        n = 1 << j
        a[n:2*n] = a[:n] | r
    return a

def rot5(x): return ((x << 1) & 31) | (x >> 4)
def rot10(x): return rot5(x & 31) | (rot5(x >> 5) << 5)
def canonical(x):
    y = x
    for _ in range(4):
        y = rot10(y)
        if y < x: return False
    return True

# Simultaneously translating all row/column indices preserves the original
# matrix. Fix the high-row subset up to translation; keep EVERY low-row subset.
hi = np.array([x for x in range(1024) if canonical(x)])
assert len(hi) == 208
size = pc[hi,None].astype(np.int16) + pc[:1024][None,:]
size = np.where((size >= 1) & (size <= 15), size, -25)

def expansion(rows):
    u,v = unions(rows[:10]), unions(rows[10:])
    return int((pc[u[hi,None] | v[None,:]] - size).min())

edges = ((0,0),(5,0),(5,5))
def deletion_witness(rows,r,c):
    # A newly failing set must contain r and no other neighbor of c.
    free = [j for j in range(20) if not (rows[j] >> c) & 1]
    assert len(free) == 13 and r not in free
    neigh = unions([rows[j] for j in free]) | (rows[r] ^ (1 << c))
    bad = np.flatnonzero(pc[neigh] < pc[:1 << 13] + 6)
    if not len(bad): return None
    s = int(bad[0])
    return (1 << r) | sum(1 << j for i,j in enumerate(free) if (s >> i) & 1)

matched = passed = hits = 0
gaps, patterns = Counter(), Counter()
first_hit = None
for a,b in product(HL,LH):
    rows = matrix(a,b)
    M = np.array([[(v >> j) & 1 for j in range(20)] for v in rows], dtype=np.int8)
    expected = [7]*10 + [6]*10
    assert M.sum(0).tolist() == M.sum(1).tolist() == expected
    mixed = M.copy()
    mixed[:10,:10] = mixed[10:,10:] = 0
    diag = matching(csr_matrix(mixed), perm_type="column").tolist()
    if -1 in diag: continue
    assert sorted(diag) == list(range(20)) and all(mixed[i,j] for i,j in enumerate(diag))
    matched += 1
    gap = expansion(rows)
    gaps[gap] += 1
    if gap < 5: continue
    passed += 1
    witnesses = [deletion_witness(rows,r,c) for r,c in edges]
    critical = tuple(int(w is not None) for w in witnesses)
    # Independent check: a sole-entry rectangle of total side size 16
    # exists iff the residual 13-by-13 graph has an independent set of 14.
    for (r,c),bit in zip(edges,critical):
        residual = M[np.ix_(M[:,c] == 0, M[r,:] == 0)]
        assert residual.shape == (13,13)
        pm = matching(csr_matrix(residual), perm_type="column")
        assert bit == int(np.any(pm == -1))
    patterns[critical] += 1
    if all(critical):
        hits += 1
        if first_hit is None:
            first_hit = dict(HL=a, LH=b, row_masks=rows, row_to_column=diag,
                             witness_row_masks=witnesses)

print("quadrants, generated, mixed-perfect, expand, all-three:",
      (len(HL),len(LH)), len(HL)*len(LH), matched, passed, hits)
print("minimum expansion |N(U)|-|U|:", sorted(gaps.items()))
print("criticality patterns in order H1-H1', H2-H1', H2-H2':", sorted(patterns.items()))
print("first hit:", first_hit)
```
