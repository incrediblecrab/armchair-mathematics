```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import sqrt
import numpy as np
from scipy.linalg import eigvalsh

E = 80
S = 1 << E
SHIFT = 2 * E

# All probes are odd/S, hence nonintegral. No monic integer principal
# determinant vanishes there. Counts are of eigenvalues strictly above m/S.
def comet_counter(k, ell):
    weights2 = [1] * (ell - 1) if k == 0 else [k] + [1] * (ell - 1) + [k]
    def count(m):
        u, v, neg = 1, m, 0
        for w in weights2:
            t = m*v - ((w*u) << SHIFT)
            neg += (v < 0) != (t < 0)
            u, v = v, t
        return neg
    return count

def arm(m, j, h):
    # Lump the h leaves into one coordinate: only h-1 zero modes are removed.
    # Return the last two scaled determinants and the arm's negative inertia.
    u, v = m, m*m - (h << SHIFT)
    neg = int(v < 0)
    for _ in range(j - 1):
        t = m*v - (u << SHIFT)
        neg += (v < 0) != (t < 0)
        u, v = v, t
    return u, v, neg

def tripod_counter(params):
    a, b, L, p, q, k = params
    def count(m):
        u, A, i = arm(m, a, p)
        v, B, j = arm(m, b, q)
        w, C, h = arm(m, L, k)
        AB = A*B
        prod = AB*C
        full = m*prod - (((u*B + v*A)*C + w*AB) << SHIFT)
        return i + j + h + ((full < 0) != (prod < 0))
    return count

def refine(count, rank, lo, hi):
    assert count(lo) >= rank > count(hi)
    while hi - lo > 2:
        mid = lo + 2*((hi - lo)//4)
        if count(mid) >= rank:
            lo = mid
        else:
            hi = mid
    return lo, hi

def locate(count, rank, estimate):
    center = int(float(estimate)*S) | 1
    radius = 1 << (E - 46)
    while True:
        lo, hi = max(1, center - radius), center + radius
        if count(lo) >= rank > count(hi):
            return lo, hi
        radius *= 2

def gap(roots):
    (bl, bh), (rl, rh) = roots
    return rl - bh, rh - bl

comets = {}
for n in range(27, 51):
    rows = []
    for k in range((n - 2)//2 + 1):
        ell = n - 2*k
        count = comet_counter(k, ell)
        roots = tuple(refine(count, r, 1, 32*S + 1) for r in (2, 1))
        gl, gh = gap(roots)
        rows.append((gl, gh, k, ell, roots))
    rows.sort()
    assert 0 < rows[0][0] and rows[0][1] < rows[1][0], (n, rows[:2])
    comets[n] = rows[0]

by_order = defaultdict(list)
for a, b, L in product(range(1, 5), range(1, 5), range(6, 25)):
    # Index 0 is the junction; each quotient arm is ordered lump-to-junction.
    d = 4 + a + b + L
    A = np.zeros((d, d))
    starts = []
    s = 1
    for j in (a, b, L):
        starts.append(s)
        for t in range(s + 1, s + j):
            A[t, t+1] = A[t+1, t] = 1
        A[s+j, 0] = A[0, s+j] = 1
        s += j + 1
    assert s == d
    for (p, q), k in product(combinations(range(2, 10), 2), range(4, 10)):
        n = 1 + a + b + L + p + q + k
        if not 27 <= n <= 50:
            continue
        params = (a, b, L, p, q, k)
        count = tripod_counter(params)
        for s, h in zip(starts, (p, q, k)):
            A[s, s+1] = A[s+1, s] = sqrt(h)
        # Numerical values only nominate probes; exact inertia accepts them.
        z = eigvalsh(A, subset_by_index=(d-2, d-1), check_finite=False)
        roots = tuple(locate(count, r, x) for r, x in zip((2, 1), z))
        gl, gh = gap(roots)
        if gl <= 0:
            roots = tuple(refine(count, r, *br) for r, br in zip((2, 1), roots))
            gl, gh = gap(roots)
        assert gl > 0
        cl, ch = comets[n][:2]
        by_order[n].append((Fraction(gl, ch), Fraction(gh, cl), params, n, roots))

def outward(lo, hi, scale):
    return int(lo*scale), -((-hi*scale).__floor__())

print("S =", S, "; tuple = (a,b,L,p,q,k)")
print("n count best_comet_k closest_tuple floor/ceil(1000 * order_min_ratio)")
for n in sorted(by_order):
    rows = by_order[n]
    best = min(rows, key=lambda row: row[1])
    print(n, len(rows), comets[n][2], best[2],
          outward(min(row[0] for row in rows), best[1], 1000))

allrows = sorted(row for rows in by_order.values() for row in rows)
print("TOTAL", len(allrows))
print("Lowest five by certified ratio lower endpoint:")
for _, _, params, n, roots in allrows[:5]:
    count = tripod_counter(params)
    roots = tuple(refine(count, r, *br) for r, br in zip((2, 1), roots))
    gl, gh = gap(roots)
    cl, ch, ck, ell, cr = comets[n]
    lo, hi = Fraction(gl, ch), Fraction(gh, cl)
    print("n, tuple, comet, ratio bounds * 10^9:",
          n, params, (ck, ell), outward(lo, hi, 10**9))
    print("  tripod: S*(lambda2,lambda1) intervals", roots,
          "counts", [count(m) for br in roots for m in br], "S*gap", (gl, gh))
    cc = comet_counter(ck, ell)
    print("  comet:  S*(lambda2,lambda1) intervals", cr,
          "counts", [cc(m) for br in cr for m in br], "S*gap", (cl, ch))
print("All except first have ratio strictly above", allrows[1][0])
```
