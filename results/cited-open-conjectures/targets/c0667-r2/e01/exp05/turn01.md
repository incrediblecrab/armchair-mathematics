```python
from functools import lru_cache
from fractions import Fraction
from math import sqrt
from collections import Counter
import numpy as np
from scipy.linalg import eigvalsh_tridiagonal

# A Jacobi matrix is specified by its squared edge weights w and its
# last diagonal entry s. All other diagonal entries are zero.
@lru_cache(None)
def seed(w, s):
    m = len(w)
    diag = np.zeros(m + 1)
    diag[-1] = s
    return float(eigvalsh_tridiagonal(
        diag, np.sqrt(w), select="i", select_range=(m, m),
        check_finite=False)[0])

@lru_cache(None)
def isolate(w, s, p):
    Q = 1 << p
    weights = tuple(c << (2*p) for c in w)
    last = len(w) - 1
    shift = s * Q

    # Sylvester criterion: z/Q is strictly above the largest root iff
    # every leading determinant is positive. All arithmetic here is integer.
    def above(z):
        u, v = 1, z
        if v <= 0:
            return False
        for i, c in enumerate(weights):
            h = (z - shift if i == last else z) * v - c*u
            if h <= 0:
                return False
            u, v = v, h
        return True

    z = int(seed(w, s) * Q)
    top = (2*max(w) + 4)*Q
    for _ in range(9):
        if not above(z-2) and above(z+2):
            return z-2, z+2
        # Integer Newton steps are hints only; no root interval is
        # accepted without the independent positive-definiteness checks.
        u, v, du, dv = 1, z, 0, 1
        for i, c in enumerate(weights):
            h = z - shift if i == last else z
            u, v, du, dv = v, h*v-c*u, dv, v+h*dv-c*du
        if not dv:
            break
        z -= v//dv
        if not 0 < z < top:
            break
    lo, hi = 0, top
    assert not above(lo) and above(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if above(mid):
            hi = mid
        else:
            lo = mid
    return lo, hi

@lru_cache(None)
def gap(plus, minus):
    p = 32
    while True:
        L, H = isolate(*plus, p)
        l, h = isolate(*minus, p)
        low, high = L-h, H-l
        if low > 0 and 100000*(high-low) <= low:
            return Fraction(low, 1 << p), Fraction(high, 1 << p)
        p *= 2

@lru_cache(None)
def comparator(n):
    # Optimize the squared reciprocal of the paper's (3.1) only to pick
    # a witness. Then compute that comet's actual gap from its adjacency.
    k = max(range(3, (n-2)//2+1), key=lambda k: (k-1)**(n-2*k-2))
    ell = n-2*k
    half = (k,) + (1,)*(ell//2-1)
    if ell % 2:
        plus, minus = (half+(2,), 0), (half, 0)
    else:
        plus, minus = (half, 1), (half, -1)
    # Reflection sectors interlace (principal minor for odd ell,
    # rank-one positive update for even ell); other leaf modes are zero.
    return k, ell, gap(plus, minus)

rows = []
N = 199
for d in range(3, (N-1)//5+1):
    budget = (N-1)//d
    for a in range(2, (budget-1)//2+1):
        for b in range(1, (budget-1)//a):
            for t in range(1, budget-a*(1+b)+1):
                n = 1+d*(t+a*(1+b))
                branch = (b, a) + (1,)*(t-1)
                # The center-deleted forest has d copies of the branch
                # radius, so interlacing gives lambda_2 exactly.
                gl, gu = gap((branch+(d,), 0), (branch, 0))
                k, ell, (cl, cu) = comparator(n)
                rows.append((gl/cu, gu/cl, (n,d,t,a,b,k,ell), gl,gu,cl,cu))

def summary(label, data):
    if not data:
        return
    r = min(data, key=lambda x: x[0])
    # Rigorously enclose the minimum gap ratio over this group.
    low = r[0]
    high = min(x[1] for x in data)
    print(label, "tuples", len(data), "orders", len({x[2][0] for x in data}),
          "strict losses", sum(x[0] > 1 for x in data),
          "min ratio in [L/1000,U/1000]", (int(1000*low), -(-1000*high//1)),
          "smallest lower endpoint at (n,d,t,a,b,k,ell)", r[2])

summary("all", rows)
summary("d=3, open orders", [x for x in rows if x[2][1]==3 and x[2][0]>=21])
summary("d>=4, open orders", [x for x in rows if x[2][1]>=4 and x[2][0]>=21])
for start, stop in [(16,20),(21,39),(40,79),(80,119),(120,159),(160,199)]:
    summary(f"n={start}..{stop}", [x for x in rows if start<=x[2][0]<=stop])

open_rows = sorted((x for x in rows if x[2][0]>=21), key=lambda x: x[0])
for x in open_rows[:2]:
    print("sample (n,d,t,a,b,k,ell)", x[2],
          "crown gap interval", str(x[3]), str(x[4]),
          "comet gap interval", str(x[5]), str(x[6]))
print("not strictly excluded:", [x[2] for x in rows if x[0]<=1][:30])
```
