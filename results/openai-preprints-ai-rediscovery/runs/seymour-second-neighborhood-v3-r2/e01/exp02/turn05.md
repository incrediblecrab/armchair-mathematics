```python
from itertools import permutations, combinations
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

# Canonicalize a seven-vertex graph by deleting a root. Its rooted key
# is (six-vertex class, least extension word under that class's automorphisms).
# The unrooted key is the least of the seven rooted keys.
p = np.array(list(permutations(range(6))))
i, j = np.array(list(combinations(range(6), 2))).T
pw = 3**np.arange(15, dtype=np.int32)
ew = 3**np.arange(6, dtype=np.int32)
extno = np.arange(729, dtype=np.int32)
digits = (extno[:, None] // ew % 3).astype(np.int8)
positions = 6*p[:, i] + p[:, j]
# If label k in the current graph corresponds to p[k] in a representative,
# this transports a root-extension word to representative coordinates.
transport = (ew[p] @ digits.T).astype(np.uint16)
size = 3**15
cid = np.full(size, 65535, dtype=np.uint16)
pid = np.empty(size, dtype=np.uint16)
minext = np.empty((21480, 729), dtype=np.uint16)
bases = []
basecodes = []
auts = []
permno = np.arange(720, dtype=np.uint16)
for lo in range(0, size, 8192):
    for code in lo + np.flatnonzero(cid[lo:lo+8192] == 65535):
        if cid[code] != 65535:
            continue
        d = code // pw % 3
        a = np.zeros((6, 6), dtype=np.int8)
        a[i, j], a[j, i] = d == 1, d == 2
        orbit = (a + 2*a.T).ravel()[positions] @ pw
        auto = orbit == code
        b = len(bases)
        assert np.all(cid[orbit] == 65535)
        cid[orbit], pid[orbit] = b, permno
        minext[b] = transport[auto].min(axis=0)
        auts.append(int(auto.sum()))
        bases.append(a)
        basecodes.append(int(code))
assert len(bases) == 21480 and sum(720//s for s in auts) == size
print("Six-vertex deletion-key tables ready.", flush=True)

# For each signed column pattern precompute the bitset of admissible
# candidate certificates. Check every recovered witness independently.
pw7 = 3**np.arange(7, dtype=np.int32)
tern = np.arange(3**7)[:, None] // pw7 % 3
sign = np.where(tern == 2, -1, tern).astype(np.int8)
pools = []
for k in range(1, 5):
    idx = np.arange(1, (k+1)**7, dtype=np.int32)
    Y = (idx[:, None] // ((k+1)**np.arange(7)) % (k+1)).astype(np.int8)
    Y = Y[(Y == k).any(axis=1)]
    table = np.empty((3**7, (len(Y)+7)//8), dtype=np.uint8)
    for lo in range(0, len(sign), 32):
        sl = slice(lo, lo+32)
        table[sl] = np.packbits(sign[sl] @ Y.T <= 0, axis=1, bitorder="little")
    pools.append((Y, table))
lsb = np.array([0] + [(q & -q).bit_length()-1 for q in range(1, 256)])

rem = [np.array([v for v in range(6) if v != d]) for d in range(6)]
inside, touch = j != 5, j == 5
# Delete old vertex d; list the surviving old vertices first, then vertex 6.
add = [digits[:, J] @ pw[touch] for J in rem]
flip = np.array([0, 2, 1], dtype=np.int32)[digits.T] * ew[5]
eye = np.eye(7, dtype=bool)

def integral(z):
    q = [Fraction(float(t)).limit_denominator(100000) for t in z]
    den = lcm(*(t.denominator for t in q))
    nums = [int(t*den) for t in q]
    g = gcd(*nums)
    assert g > 0
    return np.array([t//g for t in nums], dtype=np.int64)

allcls = all_lab = strong = strong_lab = 0
hist, fallback = Counter(), Counter()
examples = {}
for b, a in enumerate(bases):
    e = extno[minext[b] == extno]
    ties = np.ones(len(e), dtype=np.int32)
    arc = a + 2*a.T
    for d, J in enumerate(rem):
        if not len(e):
            break
        sub = (arc[J[i[inside]], J[j[inside]]] @ pw[inside]) + add[d][e]
        other_class = cid[sub]
        word = (arc[J, d] @ ew[:5]) + flip[d, e]
        other_ext = minext[other_class, transport[pid[sub], word]]
        same = (other_class == b) & (other_ext == e)
        keep = (other_class > b) | ((other_class == b) & (other_ext >= e))
        ties, e = (ties + same)[keep], e[keep]
    if not len(e):
        continue
    orbitlen = np.bincount(minext[b], minlength=729)[e]
    assert (auts[b] % orbitlen == 0).all()
    # ties is the size of the new vertex's orbit under the full group.
    group = ties * (auts[b] // orbitlen)
    assert (5040 % group == 0).all()
    mult = 5040 // group
    allcls += len(e)
    all_lab += int(mult.sum())

    G = np.zeros((len(e), 7, 7), dtype=np.int8)
    G[:, :6, :6] = a
    G[:, :6, 6], G[:, 6, :6] = digits[e] == 1, digits[e] == 2
    reach = (G != 0) | eye
    for k in range(7):
        reach |= reach[:, :, k:k+1] & reach[:, k:k+1, :]
    sc = reach.all(axis=(1, 2))
    if not sc.any():
        continue
    G, e = G[sc], e[sc]
    strong += len(G)
    strong_lab += int(mult[sc].sum())
    S = ((G@G > 0) & (G == 0) & ~eye).astype(np.int8)
    M = G - S
    cols = pw7 @ (G + 2*S)
    todo = np.arange(len(G))
    for k, (Y, table) in enumerate(pools, 1):
        meet = np.bitwise_and.reduce(table[cols[todo]], axis=1)
        ok = meet.any(axis=1)
        if ok.any():
            loc = np.flatnonzero(ok)
            byte = (meet[loc] != 0).argmax(axis=1)
            z = Y[8*byte + lsb[meet[loc, byte]]]
            found = todo[loc]
            assert (z.max(axis=1) == k).all() and (z >= 0).all()
            assert (z[:, None, :] @ M[found] <= 0).all()
            hist[k] += len(found)
            if k not in examples:
                examples[k] = (basecodes[b], int(e[found[0]]), z[0].tolist())
        todo = todo[~ok]
        if not len(todo):
            break
    for t in todo:
        B = M[t].astype(np.int64)
        res = linprog(np.zeros(7), A_ub=B.T, b_ub=np.zeros(7),
                      A_eq=np.ones((1, 7)), b_eq=[1], bounds=(0, None))
        if not res.success:
            res = linprog(np.ones(7), A_ub=-B, b_ub=-np.ones(7), bounds=(1, None))
            assert res.success
            x = integral(res.x)
            assert (x >= 1).all() and (B@x >= 1).all()
            print("PRIMAL", G[t].tolist(), x.tolist(), flush=True)
            raise SystemExit
        y = integral(res.x)
        assert (y >= 0).all() and y.sum() > 0 and (y@B <= 0).all()
        m = int(y.max())
        assert m > 4
        fallback[m] += 1
        if m not in examples:
            examples[m] = (basecodes[b], int(e[t]), y.tolist())

assert all_lab == 3**21 and sum(hist.values()) + sum(fallback.values()) == strong
print(dict(all_classes=allcls, all_labeled=all_lab, strong_classes=strong,
           strong_labeled=strong_lab, minimum_max_up_to_4=dict(sorted(hist.items())),
           beyond_4_by_witness_max=dict(sorted(fallback.items())), examples=examples))
```
