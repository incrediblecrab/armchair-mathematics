```python
from collections import Counter, deque
from itertools import combinations
from math import comb
import numpy as np

# Rebuild the atlas in this run. No files or state from earlier runs are needed.
V = range(81)
digits = np.array([[x // 3**j % 3 for j in range(4)] for x in V], dtype=np.int16)
powers = np.array([1, 3, 9, 27], dtype=np.int16)
third = (((-digits[:, None, :] - digits[None, :, :]) % 3) @ powers).tolist()
ID = bytes(range(256))

def perm(fn):
    return bytes(sum((int(t) % 3) * 3**j for j, t in enumerate(fn(*v)))
                 for v in digits) + ID[81:]

def mul(p, q):
    return p if q is ID else q if p is ID else p.translate(q)

def inv(p):
    return ID if p is ID else bytes.maketrans(p, ID)

def reduce_gens(gs):
    gs = sorted(set(gs) - {ID})
    if len(gs) <= 14:
        return gs
    from sympy.combinatorics import Permutation, PermutationGroup
    out, ps, group = [], [], None
    for g in gs:
        p = Permutation(list(g[:81]))
        if group is None or not group.contains(p):
            out.append(g)
            ps.append(p)
            group = PermutationGroup(ps)
    return out

stabs = [[perm(fn) for fn in (
    lambda a,b,c,d: (a+1,b,c,d), lambda a,b,c,d: (b,c,d,a),
    lambda a,b,c,d: (b,a,c,d), lambda a,b,c,d: (-a,b,c,d),
    lambda a,b,c,d: (a+b,b,c,d))]]
atlas, levels = [[()]], []
while atlas[-1]:
    parents = atlas[-1]
    rows, flags = [], []
    for i, C in enumerate(parents):
        blocked = set(C) | {third[a][b] for a,b in combinations(C, 2)}
        row = [None] * 81
        for x in V:
            if x in blocked or row[x] is not None:
                continue
            f = len(flags)
            flags.append((i, x))
            row[x] = (f, ID)
            todo = deque([(x, ID)])
            while todo:
                z, p = todo.popleft()
                for g in stabs[i]:
                    w = g[z]
                    if row[w] is None:
                        h = mul(p, g)
                        row[w] = (f, inv(h))
                        todo.append((w, h))
        assert all((row[x] is None) == (x in blocked) for x in V)
        rows.append(row)

    fused = [None] * len(flags)
    children, newstabs = [], []
    for f, (i, x) in enumerate(flags):
        if fused[f] is not None:
            continue
        C = tuple(sorted(parents[i] + (x,)))
        k = len(children)
        children.append(C)
        fused[f] = (k, ID)
        autos = set()
        for z, ent in enumerate(rows[i]):
            if ent is not None and ent[0] == f:
                for g in stabs[i]:
                    autos.add(mul(mul(inv(ent[1]), g), rows[i][g[z]][1]))
        for y in C:
            p, j, depth = ID, 0, 0
            for z in C:
                if z != y:
                    j, h = levels[depth][j][p[z]]
                    p = mul(p, h)
                    depth += 1
            other, h = rows[j][p[y]]
            t = mul(p, h)
            if other == f:
                autos.add(t)
            if fused[other] is None:
                fused[other] = (k, inv(t))
            else:
                assert fused[other][0] == k
        newstabs.append(reduce_gens(autos))

    # Check coverage directly: every permissible extension of each parent
    # maps by its recorded affine permutation to the claimed child.
    for C, row in zip(parents, rows):
        for x, ent in enumerate(row):
            if ent is not None:
                j, h = fused[ent[0]]
                t = mul(ent[1], h)
                assert tuple(sorted(t[z] for z in C + (x,))) == children[j]
                row[x] = (j, t)
    levels.append(rows)
    atlas.append(children)
    stabs = newstabs

print("cap representatives by size, starting at size 0:",
      [len(level) for level in atlas], flush=True)
assert len(atlas[14]) == 2489 and len(atlas[15]) == 1756
maxcap = len(atlas) - 2
mind = 29 - maxcap
print("maximum cap size:", maxcap, "minimum doubled residues in 29 triple-free reserves:", mind)
del levels, rows, stabs

six = np.array(list(combinations(range(15), 6)), dtype=np.int16)
sixmask = (1 << six.astype(np.int32)).sum(axis=1, dtype=np.int32)
pop = np.array([m.bit_count() for m in range(1 << 15)], dtype=np.int8)
fails = np.zeros(16, dtype=np.int64)
first = {}
sixcounts = Counter()
for ci, C in enumerate(atlas[15]):
    valid = np.all(digits[list(C)][six].sum(axis=1) % 3 == 0, axis=1)
    A = sixmask[valid]
    sixcounts[len(A)] += 1
    feasible = np.zeros(1 << 15, dtype=np.bool_)
    j, k = np.triu_indices(len(A))
    overlap, union = A[j] & A[k], A[j] | A[k]
    for i, a in enumerate(A):
        off = j.searchsorted(i)
        b, c = overlap[off:], union[off:]
        # a, A[j], A[k] fit iff no point occurs thrice, and every
        # point occurring twice is among the doubled residues.
        ok = (a & b) == 0
        feasible[(b | (a & c))[ok]] = True
    for bit in range(15):
        halves = feasible.reshape(-1, 2, 1 << bit)
        halves[:, 1, :] |= halves[:, 0, :]
    missing = np.flatnonzero(~feasible)
    fails += np.bincount(pop[missing], minlength=16)
    for d in range(max(0, mind), 16):
        if d not in first:
            bad = missing[pop[missing] == d]
            if len(bad):
                first[d] = (ci, C, [C[i] for i in range(15) if int(bad[0]) >> i & 1])

print("number of distinct residue-zero six-sets per cap, min/max:",
      min(sixcounts), max(sixcounts))
print("doubled / marked cases tested / cases without three disjoint sixes:")
for d in range(16):
    print(d, len(atlas[15]) * comb(15, d), int(fails[d]))
print("first failures for d >= minimum, if any:", first)
if 0 <= mind <= 15 and fails[mind] == 0:
    print("Every triple-free 29-reserve sequence forces three disjoint residue-zero sixes.")
    print("The 11 remaining indices force a fourth block of mass 2 or 3.")
    print("The only required lists are (2,2,2,2) and (2,2,2,3); neither survived turn 1.")
```
