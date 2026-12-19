```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb
from random import Random
import numpy as np
from scipy.optimize import linprog

# Unrestricted profile sieve. Every pair of points in a parity fiber has
# exactly one F7 direction. Thus the eight directional energies of a fiber
# of size m must sum to binom(m,2), not just satisfy separate bounds.
parts = [[] for _ in range(30)]
for h in combinations_with_replacement(range(8), 7):
    if sum(h) <= 29:
        parts[sum(h)].append(h)
index = [{h: i for i, h in enumerate(P)} for P in parts]
energy = [np.array([sum(v*(v-1)//2 for v in h) for h in P], dtype=np.int64)
          for P in parts]

def table(h):
    best = {0: 0}
    for v in h:
        nxt = {}
        for a, mx in best.items():
            for j in range(min(v//2, 6-a)+1):
                nxt[a+j] = min(nxt.get(a+j, 8), max(mx, v-2*j))
        best = nxt
    m = sum(h)
    out = [0]*(min(12, m//2)+1)
    for a, mx in best.items():
        r = m-2*a
        for b in range(min(6, r//2, r-mx)+1):
            out[a+b] |= 1 << a
    return out

tabs = [np.array([table(h) for h in P], dtype=np.uint8) for P in parts]
plus = np.zeros((128, 128), dtype=np.uint8)
rev = np.zeros(128, dtype=np.uint8)
for u in range(128):
    pos = [a for a in range(7) if u >> a & 1]
    rev[u] = sum(1 << (6-a) for a in pos)
    for v in range(128):
        w = 0
        for a in pos:
            w |= v << a
        plus[u, v] = w & 127
sing = [tuple(int(i == a)+int(i == b) for i in range(4))
        for a, b in combinations_with_replacement(range(4), 2)]

def pass_array(m):
    t = [tabs[v] for v in m]
    ok = np.zeros(tuple(len(s) for s in t), dtype=bool)
    for p in product(*(range(s.shape[1]) for s in t)):
        if sum(p) != 12 or not any(
            all(2*p[i]+s[i] <= m[i] for i in range(4)) and
            len({(p[i]+s[i]) % 2 for i in range(4)}) == 1 for s in sing):
            continue
        a, b, c, d = (t[i][:, p[i]] for i in range(4))
        left = plus[a[:, None], b]
        right = rev[plus[c[:, None], d]]
        ok |= (left[:, :, None, None] & right) != 0
        if ok.all():
            break
    return ok

# Histograms in two distinct directions are the row and column sums of
# a 7-by-7 zero-one matrix. Test the exact Gale--Ryser inequalities.
compat = []
for m, P in enumerate(parts):
    H = np.array(P, dtype=np.int16)
    C = np.ones((len(P), len(P)), dtype=bool)
    for k in range(1, 8):
        C &= H[:, -k:].sum(axis=1)[:, None] <= np.minimum(H, k).sum(axis=1)
    assert np.array_equal(C, C.T)
    compat.append(C)

@lru_cache(maxsize=20000)
def seven_sum(es, target):
    if target < 0:
        return False
    r, cap = 1, (1 << (target+1))-1
    for _ in range(7):
        s = 0
        for e in es:
            s |= r << e
        r = s & cap
        if not r:
            return False
    return bool((r >> target) & 1)

def sieve(m, ok):
    B = np.argwhere(~ok)
    if not len(B):
        return "every_direction", None
    target = np.array([comb(v, 2) for v in m], dtype=np.int64)
    while True:
        keep = np.ones(len(B), dtype=bool)
        for i, v in enumerate(m):
            used = np.unique(B[:, i])
            valid = np.zeros(len(parts[v]), dtype=bool)
            for h in used:
                es = tuple(map(int, np.unique(energy[v][used[compat[v][h, used]]])))
                valid[h] = seven_sum(es, int(target[i]-energy[v][h]))
            keep &= valid[B[:, i]]
        if keep.all():
            break
        B = B[keep]
        if not len(B):
            return "energy_and_two_direction_compatibility", None

    # Seek a separating linear functional for the remaining energy vectors.
    # The numerical optimizer proposes coefficients only: an exclusion is
    # accepted solely after checking a strict integer inequality on EVERY row.
    E = np.unique(np.column_stack([energy[v][B[:, i]] for i, v in enumerate(m)]),
                  axis=0)
    delta = 8*E-target
    lp = linprog(np.zeros(4), A_ub=-delta, b_ub=-np.ones(len(E)),
                 bounds=[(-10000, 10000)]*4, method="highs")
    if lp.success:
        for scale in (1, 10, 1000, 100000):
            w = np.rint(lp.x*scale).astype(np.int64)
            if int((delta @ w).min()) > 0:
                return "integer_energy_separator", tuple(map(int, w))
    return "unresolved", None

xy = [divmod(z, 14) for z in range(196)]
back = np.array([[14*((u-x) % 14)+(v-y) % 14 for u, v in xy]
                 for x, y in xy], dtype=np.intp)
def exact(A):
    D = np.zeros((15, 196), dtype=np.int64)
    D[0, 0] = 1
    pref = [D.astype(bool)]
    for i, z in enumerate(A, 1):
        k = min(i, 14)
        D[k:0:-1] += D[k-1::-1, back[z]]
        pref.append(D.astype(bool))
    assert int(D[14].sum()) == comb(29, 14)
    val = int(D[14, 0])
    if not val:
        return val, ()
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

dirs = np.array([[(y-d*x) % 7 if d < 7 else x
                  for x, y in map(lambda z: divmod(z, 7), range(49))]
                 for d in range(8)])
lines = [[np.flatnonzero(row == c).tolist() for c in range(7)] for row in dirs]
def lift(p, x):
    return x+7*((p-x) % 2)
crt = [[14*lift(i//2, z//7)+lift(i % 2, z % 7) for z in range(49)]
       for i in range(4)]

def sample_fiber(rng, m, d, noise):
    offsets = rng.sample(range(7), 7)
    line_order = [z for c in offsets for z in rng.sample(lines[d][c], 7)]
    S = set(line_order[:m])
    if noise:
        n = min(m, noise)
        rem = rng.sample(sorted(S), n)
        add = rng.sample(sorted(set(range(49))-S), n)
        S.difference_update(rem)
        S.update(add)
    return sorted(S)

def sig(m, S):
    return [index[m][tuple(sorted(np.bincount(r, minlength=7).tolist()))]
            for r in dirs[:, S]]

profiles = [p for p in combinations_with_replacement(range(30), 4) if sum(p) == 29]
statuses, seps, residual = Counter(), [], []
directions, trial_status = Counter(), Counter()
with_blind, without_blind = [], []
minimum = None
for m in profiles:
    ok = pass_array(m)
    status, w = sieve(m, ok)
    statuses[status] += 1
    if w is not None:
        seps.append((m, w))
    if status != "unresolved":
        continue
    residual.append(m)
    seed = 140829 + sum(v << (5*i) for i, v in enumerate(m))
    rng = Random(seed)
    found = 0
    cuts = []
    for trial in range(128):
        common = rng.randrange(8)
        ds = [common if trial % 4 == 0 else rng.randrange(8) for i in range(4)]
        Ss = [sample_fiber(rng, v, d, rng.randrange(1+trial % 4))
              for v, d in zip(m, ds)]
        signatures = tuple(sig(v, S) for v, S in zip(m, Ss))
        k = int(ok[signatures].sum())
        directions[k] += 1
        if k:
            trial_status["pair_certificate"] += 1
            continue
        found += 1
        A = sorted(crt[i][z] for i, S in enumerate(Ss) for z in S)
        assert len(A) == len(set(A)) == 29
        am = sum(1 << z for z in A)
        if any(am & cut == cut for cut in cuts):
            trial_status["previous_zero_subset"] += 1
            continue
        val, W = exact(A)
        if val == 0:
            print("COUNTEREXAMPLE:", [xy[z] for z in A], "D14(0)=0", flush=True)
            raise SystemExit
        trial_status["DP_positive"] += 1
        cuts.append(sum(1 << z for z in W))
        if minimum is None or val < minimum[0]:
            minimum = (val, m, trial, [xy[z] for z in A], [xy[z] for z in W])
    (with_blind if found else without_blind).append(m)

print("Unrestricted counts among 270 sorted parity profiles:", dict(statuses))
print("Integer separators (profile, coefficients):", seps)
print("Residual profiles with actual eight-direction failures in 128 trials:", with_blind)
print("Residual profiles without a failure in 128 trials:", without_blind)
print("Targeted sample: number of successful directions -> trials:", dict(sorted(directions.items())))
print("Targeted sample verdicts:", dict(trial_status))
print("Minimum fresh blind-set D14(0), profile, trial, full set, zero-sum subset:", minimum)
```
