```python
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod
from random import Random
import numpy as np

# Exhaust a blind spot of the specified pair test. Fix one F7 direction
# and one line in that direction in each parity fiber. Allow e <= 5 points
# off those four lines. In the fixed direction each transverse pair needs
# an off-line point. In every other direction each same-coset pair needs
# an off-line point. Thus none of the eight directions can pass.
#
# A marked center is the ordered tuple of the four line heights. A center
# need not be unique. Count both the normalized cases and marked sets.

def rot(mask, x):
    return ((mask << x) | (mask >> (7-x))) & 127

# Exact minimum restricted-sumset sizes over ALL horizontal row subsets.
row_min = [[8]*8 for _ in range(8)]
for X in range(128):
    n = X.bit_count()
    D = [1]+[0]*7
    for x in range(7):
        if X >> x & 1:
            for j in range(7, 0, -1):
                D[j] |= rot(D[j-1], x)
    for k in range(n+1):
        row_min[n][k] = min(row_min[n][k], D[k].bit_count())

# Independently verify the only sumset inequality used in the pooled cuts.
for u in range(1, 128):
    for v in range(1, 128):
        r = 0
        for x in range(7):
            if u >> x & 1:
                r |= rot(v, x)
        assert r.bit_count() >= min(7, u.bit_count()+v.bit_count()-1)

unseen = set(product(range(7), repeat=4))
centers = []
while unseen:
    t = min(unseen)
    orb = {tuple((a*y+b) % 7 for y in p) for p in set(permutations(t))
           for a in range(1, 7) for b in range(7)}
    assert orb <= unseen
    unseen -= orb
    centers.append((t, len(orb)))
assert sum(w for _, w in centers) == 7**4

# Projection label q = 7*(parity label) + (y mod 7).
add = np.array([[7*((q//7) ^ (v//7))+(q+v) % 7 for v in range(28)]
                for q in range(28)], dtype=np.uint8)
bit = np.array([1 << q for q in range(28)], dtype=np.uint32)

def outside_table(t, e):
    labels = [q for q in range(28) if q % 7 != t[q//7]]
    P = np.array(list(combinations_with_replacement(labels, e)), dtype=np.uint8)
    # R[j,h] records exactly the projected sums of j of multiset h's points.
    R = np.zeros((e+1, len(P)), dtype=np.uint32)
    R[0] = 1
    ss = [np.zeros(len(P), dtype=np.uint8)]
    for mask in range(1, 1 << e):
        low = mask & -mask
        x = add[ss[mask ^ low], P[:, low.bit_length()-1]]
        ss.append(x)
        R[mask.bit_count()] |= bit[x]
    eq = np.zeros(len(P), dtype=np.uint8)
    for j in range(1, e):
        eq |= (P[:, j] == P[:, j-1]).astype(np.uint8) << (j-1)
    weights = []
    for mask in range(1 << (e-1)):
        runs = [1]
        for j in range(e-1):
            if mask >> j & 1:
                runs[-1] += 1
            else:
                runs.append(1)
        weights.append(prod(comb(7, n) for n in runs))
    W = np.array(weights, dtype=np.int64)[eq]
    assert int(W.sum()) == comb(168, e)
    return P, R, W

def core_cuts(t, c, e):
    U = [0]*(e+1)
    for k in product(*(range(v+1) for v in c)):
        j = 14-sum(k)
        if not 0 <= j <= e:
            continue
        if sum(row_min[v][h]-1 for v, h in zip(c, k)) < 6:
            continue
        # These core selections attain all seven horizontal residues, for
        # EVERY choice of the c_i distinct points on the four marked lines.
        parity = 0
        for i in range(4):
            if k[i] & 1:
                parity ^= i
        need = 7*parity + (-sum(a*b for a, b in zip(t, k))) % 7
        U[j] |= 1 << need
    return U

xy = [divmod(z, 14) for z in range(196)]
back = np.array([[14*((u-x) % 14)+(v-y) % 14 for u, v in xy]
                 for x, y in xy], dtype=np.intp)
def exact(A):
    D = np.zeros((15, 196), dtype=np.int64)
    D[0, 0] = 1
    pref = [D.astype(bool)]
    for i, z in enumerate(A, 1):
        j = min(14, i)
        D[j:0:-1] += D[j-1::-1, back[z]]
        pref.append(D.astype(bool))
    assert int(D[14].sum()) == comb(29, 14)
    val = int(D[14, 0])
    if not val:
        return 0, ()
    j, s, W = 14, 0, []
    for i in range(28, -1, -1):
        if not pref[i][j, s]:
            W.append(A[i])
            s = back[A[i], s]
            j -= 1
            assert pref[i][j, s]
    assert j == s == 0 and len(set(W)) == 14
    assert all(sum(xy[z][k] for z in W) % 14 == 0 for k in (0, 1))
    return val, tuple(sorted(W))

def lift(p, r):
    return r+7*((p-r) % 2)

def point(i, x, y):
    return 14*lift(i//2, x)+lift(i % 2, y)

def instantiate(rng, t, c, out):
    A = [point(i, x, t[i]) for i in range(4) for x in rng.sample(range(7), c[i])]
    for q, n in Counter(map(int, out)).items():
        A.extend(point(q//7, x, q % 7) for x in rng.sample(range(7), n))
    assert len(A) == len(set(A)) == 29
    rng.shuffle(A)
    return A

control = [14*x+y for x in range(14) for y in (0, 1)]+[2]
v, W = exact(control)
assert v == 91
print("Blind control: two full rows y=0,1 plus (0,2): D14(0) =", v,
      "witness", [xy[z] for z in W], flush=True)

rng = Random(140405)
stats = Counter()
best = None
residual_examples = []
print("marked-center orbits:", len(centers), flush=True)
for e in range(1, 6):
    total_proj = bad_proj = total_sets = bad_sets = 0
    for t, mult in centers:
        P, R, weights = outside_table(t, e)
        learned = []
        for d in product(range(e), repeat=4):
            if sum(d) != e-1:
                continue
            c = tuple(7-v for v in d)
            U = core_cuts(t, c, e)
            covered = np.zeros(len(P), dtype=bool)
            for j, mask in enumerate(U):
                if mask:
                    covered |= (R[j] & np.uint32(mask)) != 0
            ids = np.flatnonzero(~covered)
            hweight = mult*prod(comb(7, v) for v in d)
            total_proj += mult*len(P)
            bad_proj += mult*len(ids)
            total_sets += hweight*int(weights.sum())
            bad_sets += hweight*int(weights[ids].sum())
            if len(ids) and len(residual_examples) < 12:
                residual_examples.append((t, c, tuple(map(int, P[ids[0]])), len(ids)))
            # Probe an actual blind set in every size/center branch; prioritize
            # any uncovered projections. Reuse an explicit 14-subset as a cut.
            todo = ([int(ids[k]) for k in rng.sample(range(len(ids)), min(6, len(ids)))]
                    if len(ids) else [rng.randrange(len(P))])
            for idx in todo:
                A = instantiate(rng, t, c, P[idx])
                am = sum(1 << z for z in A)
                if any(am & cut == cut for cut in learned):
                    stats["previous_zero_subset"] += 1
                    continue
                val, W = exact(A)
                if val == 0:
                    print("COUNTEREXAMPLE:", sorted(xy[z] for z in A), "D14(0)=0", flush=True)
                    raise SystemExit
                stats["DP_positive"] += 1
                learned.append(sum(1 << z for z in W))
                if best is None or val < best[0]:
                    best = (val, sorted(xy[z] for z in A), [xy[z] for z in W])
    assert total_proj == 7**4*comb(e+2, 3)*comb(23+e, e)
    assert total_sets == 7**4*comb(28, e-1)*comb(168, e)
    print("e =", e, "marked projection cases:", total_proj, "unresolved:", bad_proj,
          "marked actual sets:", total_sets, "unresolved:", bad_sets, flush=True)
print("Residual projection examples (center, core sizes, outlier labels, branch count):",
      residual_examples)
print("Concrete blind trials:", dict(stats), "minimum fresh DP (excluding control):", best)
```
