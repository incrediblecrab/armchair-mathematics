```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
import numpy as np
import sympy as sp
from scipy.spatial import ConvexHull
from sympy.matrices.normalforms import hermite_normal_form

# Count every slice at once using a bivariate cone: a=m-h, b=sh.
# Its two degrees record the coefficients of B_0^g and B_w^g.
def rot(x, j):
    a, b = x
    return ((a, b), (-b, a-b), (b-a, -a))[j % 3]

def act(v, shift, diag, central=0):
    u = tuple(rot(x, central + i*diag) for i, x in enumerate(v))
    return tuple(u[(i-shift) % 3] for i in range(3))

def orbit(v):
    return sorted({act(v, i, j, k) for i in range(3)
                   for j in range(3) for k in range(3)})

zero, one, pi = (0, 0), (1, 0), (1, -1)
bottom = orbit((one, zero, zero))
classes = ("1", "Z", "D", "S", "SD", "SD2")
def projected(v, g):
    if g == "1":
        return sum(v, ())
    if g == "Z":
        return ()
    i, j = {"D": (0, 1), "S": (1, 0), "SD": (1, 1), "SD2": (1, 2)}[g]
    u = act(v, i, j)
    uu = act(u, i, j)
    return tuple(v[0][k]+u[0][k]+uu[0][k] for k in range(2))

def det_exact(A):
    a = A.tolist()
    n = len(a)
    sign, div = 1, 1
    for j in range(n-1):
        if not a[j][j]:
            k = next((k for k in range(j+1, n) if a[k][j]), None)
            if k is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        piv = a[j][j]
        for k in range(j+1, n):
            for l in range(j+1, n):
                a[k][l] = (piv*a[k][l]-a[k][j]*a[j][l])//div
        div = piv
    return sign*a[-1][-1]

def triangulate(raw, R):
    # Floating hull only proposes simplices. Certify lower supports and
    # coverage exactly: every unpaired ridge must support the whole cone.
    n, e = R.shape
    rng = np.random.default_rng(312710)
    for attempt in range(8):
        ht = rng.integers(1, 1000001, n, dtype=np.int64)
        if n == e:
            proposed = [tuple(range(n))]
        else:
            lift = np.column_stack((raw[:, :-2], raw[:, -1], ht))
            hull = ConvexHull(lift)
            proposed = {tuple(sorted(map(int, I))) for I, eq in
                        zip(hull.simplices, hull.equations) if eq[-2] < 0}
        cones, ridges = [], {}
        bad = False
        for I in sorted(proposed):
            ix = list(I)
            A = R[ix].T
            d = abs(det_exact(A))
            if not d:
                continue
            U = np.rint(d*np.linalg.inv(A)).astype(np.int64)
            assert np.array_equal(U @ A, d*np.eye(e, dtype=np.int64))
            side = U @ R.T
            slack = ht*d - ht[ix] @ side
            if np.min(slack) < 0:
                continue
            if np.count_nonzero(slack == 0) != e:
                bad = True
                break
            for j in range(e):
                ridge = I[:j] + I[j+1:]
                old = ridges.get(ridge, (0, False))[0]
                ridges[ridge] = (old+1, bool(np.all(side[j] >= 0)))
            cones.append((ix, A, U, d))
        if not bad and cones and all(k == 2 or (k == 1 and bd)
                                     for k, bd in ridges.values()):
            break
    else:
        raise ArithmeticError("Could not certify a complete triangulation")
    while True:
        interior = rng.integers(1, 100001, n, dtype=np.int64) @ R
        if all(np.all(U @ interior != 0) for _, _, U, _ in cones):
            return cones, interior

def slice_counter(w, g):
    c = 1 if g == "1" else 3
    sw = sum(sum(x) for x in w)
    raw = np.array(sorted({projected(v, g)+(a, b)
                           for O, a, b in ((bottom, c, 0), (orbit(w), 0, c))
                           for v in O}), dtype=np.int64)
    R = raw.copy()
    # In a shift-fixed line the three coordinates have the same residue
    # modulo (1-omega), so their sigma sum is 0 mod 3.
    sig = R[:, :-2].sum(axis=1) if g in ("1", "D") else 0
    new = R[:, -2] - sig + sw*R[:, -1]
    assert np.all(new % 3 == 0)
    R[:, -2] = new//3  # coordinates in the actual congruence lattice
    cones, interior = triangulate(raw, R)
    e = R.shape[1]
    W = Counter()
    for ix, A, U, d in cones:
        opens = U @ interior < 0
        if d == 1:
            al = opens.astype(np.int64)[None, :]
        else:
            H = hermite_normal_form(sp.Matrix(A.tolist()))
            diag = tuple(int(H[j, j]) for j in range(e))
            assert sp.prod(diag) == d
            reps = np.indices(diag, dtype=np.int64).reshape(e, d).T
            al = (reps @ U.T) % d
            al += d*((al == 0) & opens)
        deg = al @ raw[ix, -2:]
        assert np.all(deg % d == 0)
        deg //= d
        p = int(np.count_nonzero(raw[ix, -2]))
        q = e-p
        assert p and q
        stride = e*c+1
        hist = np.bincount(deg[:, 0]*stride+deg[:, 1])
        for k in np.flatnonzero(hist):
            i, j = divmod(int(k), stride)
            W[p, q, i, j] += int(hist[k])
    terms = tuple((*key, u) for key, u in W.items())
    @lru_cache(None)
    def count(a, b):
        return sum(u*comb((a-i)//c+p-1, p-1)*comb((b-j)//c+q-1, q-1)
                   for p, q, i, j, u in terms
                   if a >= i and b >= j and (a-i)%c == (b-j)%c == 0)
    assert count(0, 0) == 1
    return count, (len(cones), sum(W.values()), len(W))

x = sp.Symbol("x")
def coeffs(p):
    p = sp.Poly(p, x)
    return [int(p.nth(i)) for i in range(p.degree()+1)]
dets = [coeffs((1-x)**8), coeffs((1-x)**2*(1+x+x*x)**3)] + [
    coeffs((1-x)**2*(1-x**3)**2)]*4

def traces(C, s):
    F = [[sum(cnt(m-h, s*h) for h in range(m+1)) for m in range(24)]
         for cnt in C]
    T = [[sum(v*f[k-3*i] for i, v in enumerate(det) if 3*i <= k)
          for k in range(24)] for f, det in zip(F, dets)]
    rows = []
    for a, z, *bs in zip(*T):
        L = sum(bs)
        nums = [a+2*z+6*L]+[a+2*z-3*L+9*b for b in bs]+[a-z]
        assert all(u % d == 0 for u,d in zip(nums, (27,)*5+(9,)))
        rows.append(tuple(nums))
    return rows, tuple(t[4] for t in T), tuple(f[1] for f in F)

basis = [sp.Poly(factorial(6)//factorial(j)*sp.prod(x-i for i in range(j)), x)
         for j in range(7)]
@lru_cache(None)
def signcheck(ds):
    # Isolate all nonnegative real roots of 720 times the numerator.
    # Sampling integers adjacent to each isolator tests every possible
    # sign interval that contains an integer, including the final ray.
    p = sum((u*f for u, f in zip(ds, basis)), sp.Poly(0, x))
    if p.is_zero:
        return None, 0
    intervals = p.intervals(inf=0, eps=sp.Rational(1, 4))
    tests = {0}
    for (lo, hi), _ in intervals:
        tests.update(range(max(0, int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
    return next((n for n in sorted(tests) if p.eval(n) < 0), None), len(intervals)

for label, w in (("pi*(1,1,1)", (pi, pi, pi)),
                 ("(1,1,0)", (one, one, zero)),
                 ("(1,pi,0)", (one, pi, zero))):
    print("VECTOR", label, flush=True)
    data = [slice_counter(w, g) for g in classes]
    C = [u for u, _ in data]
    print("certified (simplices,box points,terms)", [v for _, v in data], flush=True)
    for r in (1, 2, 3):
        samples = [traces(C, r+3*n) for n in range(8)]
        print("r", r, "F(1)", samples[0][2], "T(4)", samples[0][1],
              "q^4 multiplicities", tuple(u//d for u,d in
                  zip(samples[0][0][4], (27,)*5+(9,))), flush=True)
        roots, negatives, identzero = 0, [], 0
        interior_min = [None]*7
        for k in range(24):
            for j in range(6):
                vs = [t[0][k][j] for t in samples]
                ds = []
                while vs:
                    ds.append(vs[0])
                    vs = [b-a for a,b in zip(vs,vs[1:])]
                assert ds.pop() == 0  # independent eighth evaluation
                if not any(ds):
                    identzero += 1
                n, nr = signcheck(tuple(ds))
                roots += nr
                if n is not None:
                    val = sum(v*comb(n,i) for i,v in enumerate(ds) if i <= n)
                    negatives.append((k,j,r+3*n,val,9 if j==5 else 27))
                if 4 <= k <= 19 and j < 5:
                    for i,u in enumerate(ds):
                        assert u % 27 == 0
                        v = u//27
                        interior_min[i] = v if interior_min[i] is None else min(interior_min[i],v)
        print("144 numerator polynomials; identically zero", identzero,
              "nonnegative real roots across nonzero polynomials", roots,
              "min Newton coefficients of linear multiplicities k=4..19", interior_min,
              "negative integer witnesses (k,j,s,numerator,denominator)", negatives,
              flush=True)
```
