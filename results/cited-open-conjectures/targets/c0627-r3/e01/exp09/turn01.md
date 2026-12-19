```python
from functools import lru_cache
from itertools import product, combinations
from math import comb
import numpy as np

@lru_cache(None)
def choices(caps):
    b = np.indices(tuple(a + 1 for a in caps), dtype=np.int64).reshape(len(caps), -1).T
    w = np.ones(len(b), dtype=np.int64)
    for j, a in enumerate(caps):
        w *= np.array([comb(a, i) for i in range(a + 1)])[b[:, j]]
    return b, b.sum(axis=1), w

def forced(q, A, F, B, extras, L):
    # Rows of F are the other basis. Distinct blocks remain indexed even
    # when two blocks have the same group element.
    b, lengths, weights = choices(tuple(B))
    t = b @ F
    tables = [np.array([comb(a, j) if j <= a else 0 for j in range(q)])
              for a in A]
    N = 0
    for ds in product(*(range(m + 1) for _, m in extras)):
        h = sum(d * v for d, (v, _) in zip(ds, extras))
        c = (-t - h) % q
        ix = np.flatnonzero(lengths + sum(ds) + c.sum(axis=1) == L)
        if not len(ix):
            continue
        w = weights[ix].copy()
        for j, table in enumerate(tables):
            w *= table[c[ix, j]]
        mult = 1
        for d, (_, m) in zip(ds, extras):
            mult *= comb(m, d)
        N += mult * int(w.sum())
    return N

stats = {}
def test(name, label, q, A, F, B, core, tail):
    r = len(A)
    L = r*q
    n = sum(A) + sum(B) + sum(m for _, m in core + tail)
    assert n == 2*L-r and comb(n, L) < 2**63
    s = stats.setdefault(name, dict(tested=0, core_zero=0, full_zero=0,
                                    min_core=None, min_rescued=None))
    s["tested"] += 1
    N = forced(q, A, F, B, core, L)
    if s["min_core"] is None or N < s["min_core"][0]:
        s["min_core"] = (N, label)
    if N == 0:
        s["core_zero"] += 1
        M = forced(q, A, F, B, core + tail, L)
        if M == 0:
            s["full_zero"] += 1
            if "first_zero" not in s:
                s["first_zero"] = (label, q, A, F.tolist(), B,
                    [(v.tolist(), m) for v, m in core + tail])
        elif s["min_rescued"] is None or M < s["min_rescued"][0]:
            s["min_rescued"] = (M, label)

# Ternary rank four: split a copy of the last F direction by a vector
# in the span of the first three. Adjust F's closing term to keep sum zero.
q, r = 3, 4
E = np.eye(r, dtype=np.int64)
for signs in product((1, -1), repeat=r):
    F = np.diag(signs)
    for shift in product(range(q), repeat=r-1):
        d = np.array(shift + (0,))
        core = [(E.sum(0), 1), (F.sum(0)-d, 1), (F[-1]+d, 1)]
        test("q3 r4 split", (signs, shift), q, [2]*r, F, [2,2,2,1],
             core, [(E[0], 1), (-E[0], 1)])

# Rank five: F_j=-e_j+sum_{i<j} a_ij e_i. Test every ternary shear,
# and every binary-coefficient shear lifted to exponent four.
for q, alphabet in [(4, range(2)), (3, range(3))]:
    r = 5
    E = np.eye(r, dtype=np.int64)
    ij = list(combinations(range(r), 2))
    rows, cols = zip(*[(j,i) for i,j in ij])
    triangle = [(E[0],1), (E[1],1), (-E[0]-E[1],1)]
    for coeff in product(alphabet, repeat=len(ij)):
        F = -E.copy()
        F[rows, cols] = coeff
        core = [(E.sum(0),1), (F.sum(0),1)]
        test(f"q{q} r5 two atoms", coeff, q, [q-1]*r, F, [q-1]*r,
             core, triangle)
        if q == 4:
            # One puncture in each basis, replenished by a single spike type.
            A, B = [2,3,3,3,3], [3,3,3,3,2]
            test("q4 r5 punctured + spike", coeff, q, A, F, B,
                 [], [(E.sum(0), r+2)])
    for name in stats:
        if name.startswith(f"q{q} "):
            print(name, stats[name], flush=True)
```
