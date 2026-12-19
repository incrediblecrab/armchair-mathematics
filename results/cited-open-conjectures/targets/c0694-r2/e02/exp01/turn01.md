```python
import itertools
from collections import Counter
from math import factorial
import numpy as np
from scipy.sparse import coo_matrix

# One-line images on 0,...,15. Left multiplication by (i j) swaps entries i,j.
suffix = [14, 15, 9, 10, 11, 12, 13]
w = np.array([16**i for i in range(4, -1, -1)], dtype=np.int64)

def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011
    return c

inv = [8] + [next(y for y in range(1, 8) if mul(x, y) == 1)
             for x in range(1, 8)] + [0]
gens = [tuple([x ^ 1 for x in range(8)] + [8]),
        tuple([mul(x, 2) for x in range(8)] + [8]),
        tuple(inv), tuple([mul(x, x) for x in range(8)] + [8])]
group = [tuple(range(9))]
seen = set(group)
for p in group:
    for s in gens:
        q = tuple(p[i] for i in s)
        if q not in seen:
            seen.add(q)
            group.append(q)
assert len(group) == 1512
P = np.array(group, dtype=np.uint8)

def rank9(a):
    r = np.zeros(len(a), dtype=np.int32)
    for i in range(8):
        r += factorial(8-i) * (a[:, i+1:] < a[:, i:i+1]).sum(axis=1)
    return r

def unrank9(k):
    u = list(range(9))
    q = []
    for i in range(8, -1, -1):
        j, k = divmod(k, factorial(i))
        q.append(u.pop(j))
    return np.array(q, dtype=np.uint8)

# P acts on positions of the nine images. For a suffix spanning only a
# hyperplane, its pointwise affine stabilizer also permutes the eight outsiders.
orbit = np.full(factorial(9), -1, dtype=np.int32)
qreps = []
for k in range(len(orbit)):
    if orbit[k] == -1:
        q = unrank9(k)
        ids = rank9(q[P])
        assert np.all(orbit[ids] == -1) and len(np.unique(ids)) == 1512
        orbit[ids] = len(qreps)
        qreps.append(q)
assert len(qreps) == 240
K = np.array([[0] + [1 + (x ^ d) for x in range(8)]
              for d in range(8)], dtype=np.uint8)
small = np.full(240, -1, dtype=np.int32)
sreps, sstab = [], []
for j, q in enumerate(qreps):
    if small[j] == -1:
        ids = np.unique(orbit[rank9(K[:, q])])
        assert np.all(small[ids] == -1)
        small[ids] = len(sreps)
        sreps.append(q)
        sstab.append(8 // len(ids))
tables = np.stack((orbit, small[orbit]))

# Normalize a tuple under AGL by translating its first point to zero
# and sending successive independent differences to 1,2,4,8.
bases = [()]
steps, maps = [], []
for b in bases:
    span = [0]
    for v in b:
        span += [v ^ x for x in span]
    st = len(steps)
    row = [st] * 16
    for v in range(1, 16):
        if v not in span:
            row[v] = len(bases)
            bases.append(b + (v,))
    steps.append(row)
    while len(span) < 16:
        v = next(x for x in range(1, 16) if x not in span)
        span += [v ^ x for x in span]
    maps.append(np.argsort(span))
step = np.array(steps, dtype=np.int32)
lin = np.array(maps, dtype=np.uint8)

def suffixes(s):
    if len(s) == 7:
        yield s
    else:
        bound = min(16, (1 << max(s).bit_length()) + 1)
        for v in range(bound):
            if v not in s:
                yield from suffixes(s + (v,))

patterns = sorted(suffixes((0, 1)))
best, transforms = [], []
for s in patterns:
    choices = []
    for i in range(5):
        a = s[:2] + s[2+i:] + s[2:2+i]
        st = 0
        for v in a[1:]:
            st = step[st, v]
        choices.append((tuple(int(lin[st, v]) for v in a), st))
    assert len({a for a, _ in choices}) == 5
    a, st = min(choices)
    best.append(a)
    transforms.append(lin[st])

keys = np.array([s[2:] for s in patterns]) @ w
assert np.all(keys[:-1] < keys[1:])
blocks = sorted(set(best))
offset, reps, stabs = {}, [], []
for s in blocks:
    offset[s] = len(reps)
    hyp = max(s) < 8
    qs = np.array(sreps if hyp else qreps)
    comp = np.array(sorted(set(range(16)) - set(s)), dtype=np.uint8)
    a = np.empty((len(qs), 16), dtype=np.uint8)
    a[:, :9] = comp[qs]
    a[:, suffix] = s
    reps.extend(a)
    stabs.extend(sstab if hyp else [1]*len(qs))
reps = np.array(reps)
stabs = np.array(stabs)
offs = np.array([offset[s] for s in best])
kind = np.array([int(max(s) < 8) for s in best])
rels = []
for s, h in zip(best, transforms):
    m = np.full(16, 255, dtype=np.uint8)
    m[sorted(set(range(16)) - set(s))] = np.arange(9)
    rels.append(m[h])
rels = np.array(rels)

def identify(a):
    v = a[:, suffix]
    origin = v[:, :1]
    d = v ^ origin
    st = np.zeros(len(a), dtype=np.int32)
    for x in d[:, 1:].T:
        st = step[st, x]
    code = lin[st[:, None], d[:, 2:]] @ w
    j = np.searchsorted(keys, code)
    assert np.array_equal(keys[j], code)
    q = rels[j[:, None], lin[st[:, None], a[:, :9] ^ origin]]
    assert q.max() < 9
    return offs[j] + tables[kind[j], rank9(q)]

assert np.array_equal(identify(reps), np.arange(len(reps)))
par = sum((reps[:, i+1:] < reps[:, i:i+1]).sum(axis=1)
          for i in range(15)) % 2
even, odd = np.flatnonzero(par == 0), np.flatnonzero(par == 1)
assert len(even) == len(odd) == 4332
for ids in [even, odd]:
    assert sum(7560 * 322560 // int(stabs[i]) for i in ids) == factorial(16)//2
print("normalized suffixes, cyclic suffix orbits:", len(patterns), len(blocks))
print("double cosets by stabilizer order (even, odd):",
      [sorted(Counter(stabs[ids].tolist()).items()) for ids in [even, odd]])

ts = []
for i, j in itertools.combinations(range(16), 2):
    p = list(range(16))
    p[i], p[j] = p[j], p[i]
    ts.append(p)
ts = np.array(ts)
ei = np.full(len(reps), -1, dtype=np.int32)
ei[even] = np.arange(len(even))
adj = []
for a in range(0, len(odd), 64):
    x = reps[odd[a:a+64]][:, ts].reshape(-1, 16)
    adj.append(ei[identify(x)].reshape(-1, 120))
adj = np.concatenate(adj)
assert adj.min() >= 0
M = coo_matrix((np.ones(adj.size, dtype=np.int16),
                (np.repeat(np.arange(len(odd)), 120), adj.ravel())),
               shape=(len(odd), len(even))).tocsr()
assert np.all(M.sum(axis=1).A1 == 120)
good = np.ones(len(even), dtype=bool)
good[np.unique(M.indices[M.data > 1])] = False
width = M[:, good].getnnz(axis=1)
print("matrix nnz, entry histogram, admissible columns, empty rows:",
      M.nnz, sorted(Counter(M.data.tolist()).items()), int(good.sum()), int((width == 0).sum()))

# Look for a small independently interpretable obstruction in the full matrix.
R = np.flatnonzero(stabs[odd] == 8)
C = np.flatnonzero(stabs[even] == 8)
B = M[R][:, C]
other = M[R][:, stabs[even] != 8]
print("order-8 rows, columns:", len(R), len(C))
print("column sums restricted to order-8 rows for order-8 columns:",
      sorted(Counter(B.sum(axis=0).A1.tolist()).items()))
print("unit entries from order-8 rows to lower-stabilizer columns:",
      int((other.data == 1).sum()))

def show(p):
    return ''.join(format(int(x), 'x') for x in p)

if np.any(width == 0):
    r = next((int(i) for i in R if width[i] == 0), int(np.argmin(width)))
    row = M.getrow(r)
    print("UNSAT. Uncoverable odd representative (hex images):", show(reps[odd[r]]))
    print("its nonzero multiplicities:", sorted(Counter(row.data.tolist()).items()))
    csc = M.tocsc()
    for c in row.indices[row.data == 1]:
        k, end = csc.indptr[c:c+2]
        k += int(np.argmax(csc.data[k:end]))
        rr = csc.indices[k]
        assert csc.data[k] > 1
        print("unit column, disqualifying odd representative, multiplicity:",
              show(reps[even[c]]), show(reps[odd[rr]]), int(csc.data[k]))
else:
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    pool = IDPool(start_from=len(even)+1)
    with Solver(name='g4') as sat:
        for i in range(len(odd)):
            cols = M.indices[M.indptr[i]:M.indptr[i+1]]
            lits = (cols[good[cols]] + 1).tolist()
            sat.add_clause(lits)
            sat.append_formula(CardEnc.atmost(lits, bound=1, vpool=pool,
                                              encoding=EncType.seqcounter).clauses)
        if not sat.solve():
            print("UNSAT by exact SAT")
        else:
            model = set(sat.get_model())
            sel = [int(c) for c in np.flatnonzero(good) if int(c)+1 in model]
            sums = M[:, sel].sum(axis=1).A1
            assert np.all(sums == 1)
            assert sum(7560*322560//int(stabs[even[c]]) for c in sel) == factorial(14)
            print("SAT; verified row sums:", Counter(sums.tolist()))
            print("selected even representatives:", [show(reps[even[c]]) for c in sel])
```
