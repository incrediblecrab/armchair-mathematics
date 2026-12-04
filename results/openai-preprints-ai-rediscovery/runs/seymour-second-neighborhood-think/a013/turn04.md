```python
from itertools import permutations, combinations, product
from fractions import Fraction
from math import gcd, lcm
from functools import reduce
from time import monotonic
import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog

# With lexicographically indexed permutations, the seed uses only even offsets.
# Check the decomposition before reducing the attachment search to nine vertices.
S = list(permutations(range(3)))
def mul(a, b):
    return tuple(a[b[i]] for i in range(3))
def inv(a):
    return tuple(a.index(i) for i in range(3))

masks = [[0, 0, 25], [25, 8, 1], [0, 24, 8]]
seed = np.array([
    [(masks[i][j] >> S.index(mul(inv(g), h))) & 1
     for j in range(3) for h in S]
    for i in range(3) for g in S
], dtype=np.int8)
c = (1, 2, 0)
even = [S[0], c, mul(c, c)]
odd = [mul((1, 0, 2), g) for g in even]
comp = [[6*i + S.index(g) for i in range(3) for g in coset]
        for coset in (even, odd)]
base = seed[np.ix_(comp[0], comp[0])]
assert np.array_equal(base, seed[np.ix_(comp[1], comp[1])])
assert not seed[np.ix_(comp[0], comp[1])].any()
assert not seed[np.ix_(comp[1], comp[0])].any()
assert not (seed & seed.T).any()
print("Two isomorphic nine-vertex components; no arcs between them.", flush=True)

# For any one-vertex attachment, the gap at the new vertex is the sum
# of its two component contributions. Keep a component with positive
# contribution. Its old vertices lose no first neighbors and can only
# lose second neighbors. Thus a strict full attachment gives a strict
# component attachment, without any symmetry assumption on the weights.

aut = [tuple(p) + tuple(3 + (i+k)%3 for i in range(3))
                + tuple(6 + (i+k)%3 for i in range(3))
       for p in permutations(range(3)) for k in range(3)]
assert all(np.array_equal(base, base[np.ix_(p, p)]) for p in aut)
ids = np.arange(3**9, dtype=np.int64)
powers = 3**np.arange(9, dtype=np.int64)
digits = (ids[:, None] // powers % 3).astype(np.int8)
eye = np.eye(10, dtype=np.int8)
deadline = monotonic() + 250

def exact_ray(floats, M, primal):
    for bound in (8, 32, 128, 512, 4096, 65536, 1000000):
        q = [Fraction(float(t)).limit_denominator(bound) for t in floats]
        d = lcm(*(b.denominator for b in q))
        a = [b.numerator * (d // b.denominator) for b in q]
        g = reduce(gcd, a, 0)
        if not g:
            continue
        a = [b // g for b in a]
        if min(a) < 0 or max(a) >= 2**55:
            continue
        v = np.array(a, dtype=np.int64)
        if primal:
            if min(a) > 0 and np.all(M @ v > 0):
                return v
        elif np.all(v @ M <= 0):
            return v
    raise ArithmeticError("Failed exact integer certificate reconstruction")

class Hit(Exception):
    pass
class Deadline(Exception):
    pass

def search_core(B):
    stab = [p for p in aut if np.array_equal(B, B[np.ix_(p, p)])]
    canonical = ids.copy()
    for p in stab:
        canonical = np.minimum(canonical, digits[:, p] @ powers)
    assert np.array_equal(canonical[canonical], canonical)
    reps = np.unique(canonical)
    t = digits[reps]
    adj = np.zeros((len(t), 10, 10), dtype=np.int8)
    adj[:, :9, :9] = B
    adj[:, :9, 9] = t == 1
    adj[:, 9, :9] = t == 2
    assert not (adj & adj.transpose(0, 2, 1)).any()
    # Products count at most ten paths; subtraction is of endpoint indicators.
    second = ((adj @ adj) > 0) & (adj == 0) & (eye == 0)
    mats = adj - second.astype(np.int8)
    left = np.arange(len(t))
    nlp = 0

    def discard(y):
        nonlocal left
        assert np.all(y >= 0) and np.any(y > 0) and int(y.max()) < 2**55
        if left.size:
            residuals = np.einsum("i,nij->nj", y, mats[left], dtype=np.int64)
            left = left[np.any(residuals > 0, axis=1)]

    for y in eye.astype(np.int64):
        discard(y)
    for k in range(3):
        y = np.array([0]*3 + [1]*6 + [0], dtype=np.int64)
        y[k] = 1
        discard(y)

    while left.size:
        if monotonic() > deadline:
            raise Deadline
        j = int(left[0])
        M = mats[j]
        lp = linprog(np.zeros(10), A_ub=M.T, b_ub=np.zeros(10),
                     A_eq=np.ones((1, 10)), b_eq=[1], bounds=(0, None),
                     method="highs")
        nlp += 1
        if lp.success:
            y = exact_ray(lp.x, M, False)
            before = len(left)
            discard(y)
            assert len(left) < before
        else:
            # A floating-point infeasibility verdict never excludes a graph.
            lp2 = linprog(np.ones(10), A_ub=-M, b_ub=-np.ones(10),
                          bounds=(1, None), method="highs")
            if not lp2.success:
                raise ArithmeticError((lp.message, lp2.message))
            w = exact_ray(lp2.x, M, True)
            rows = [sum(int(v) << i for i, v in enumerate(row)) for row in adj[j]]
            print("STRICT WITNESS: row masks", rows, "weights", w.tolist(),
                  "exact gaps", (M @ w).tolist(), flush=True)
            raise Hit
    return len(reps), nlp

# Also try breaking the core's symmetries: change the orientation state
# (absent, forward, backward) of up to two unordered pairs before attaching.
pairs = list(combinations(range(9), 2))
def cores(radius):
    for changed in combinations(pairs, radius):
        for choices in product((1, 2), repeat=radius):
            B = base.copy()
            for (i, j), h in zip(changed, choices):
                state = (int(base[i, j]) + 2*int(base[j, i]) + h) % 3
                B[i, j], B[j, i] = state == 1, state == 2
            yield B

def run():
    for radius in range(3):
        seen = set()
        named = classes = tested = solves = 0
        for B in cores(radius):
            if B.tobytes() in seen:
                continue
            orbit = {B[np.ix_(p, p)].tobytes() for p in aut}
            assert seen.isdisjoint(orbit)
            try:
                nr, nl = search_core(B)
            except Deadline:
                print("Partial radius", radius, ": fully covered", named,
                      "labeled core/attachment pairs in", classes,
                      "core orbits; no hit among those.", flush=True)
                return
            except Hit:
                return
            seen.update(orbit)
            named += len(orbit)*len(ids)
            classes += 1
            tested += nr
            solves += nl
        assert len(seen) == (1, 72, 2520)[radius]
        print("Completed radius", radius, ":", named, "labeled cases;",
              classes, "core orbits;", tested, "attachment representatives;",
              solves, "LP-generated integer duals; no strict weights.", flush=True)
run()
```
