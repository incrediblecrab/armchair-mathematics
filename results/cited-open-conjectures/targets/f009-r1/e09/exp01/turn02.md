```python
from itertools import product, combinations, islice
from collections import defaultdict
from functools import reduce
from math import gcd
import numpy as np

# Compute the entire numerator for the face-valid p=5 edits, so a zero
# sign multiplicity in degree two cannot conceal a failure in another degree.
p = 5
B = [tuple((v >> i) & 1 for i in range(p)) for v in range(32)]
def encode(v):
    return sum(int(a) << i for i, a in enumerate(v))
def orbit(v):
    return {encode(tuple(B[v][(j + e*i) % p] for i in range(p)))
            for j in range(p) for e in (-1, 1)}
orbs = {v: orbit(v) for v in range(32) if v == min(orbit(v))}
reps = tuple(orbs)
seed = {0, 1, 5}
assert len(reps) == 8

def det(A):
    if A.shape[1] == 1:
        return A[:, 0, 0]
    return sum((-1)**i * A[:, 0, i] *
               det(np.delete(A[:, 1:, :], i, axis=2))
               for i in range(A.shape[1]))

def facets(U):
    # All primitive supporting hyperplanes, by exact affine minors.
    U = np.asarray(U, dtype=np.int64)
    n, d = U.shape
    out = set()
    it = combinations(range(n), d)
    while chunk := list(islice(it, 4096)):
        V = U[np.asarray(chunk)]
        D = V[:, 1:] - V[:, :1]
        A = np.stack([(-1)**i * det(np.delete(D, i, axis=2))
                      for i in range(d)], axis=1)
        b = -(A * V[:, 0]).sum(axis=1)
        H = A @ U.T + b[:, None]
        lo, hi = H.min(axis=1), H.max(axis=1)
        keep = ((lo < 0) & (hi == 0)) | ((hi > 0) & (lo == 0))
        F = np.column_stack((A[keep], b[keep]))
        if len(F):
            F *= np.where(hi[keep] == 0, 1, -1)[:, None]
            F //= np.gcd.reduce(np.abs(F), axis=1)[:, None]
            out.update(map(tuple, np.unique(F, axis=0).tolist()))
    return np.array(sorted(out), dtype=np.int64)

def passes(S):
    if not S - {0, 31}:
        return True
    # Invariant normal for rotations is constant. Nontrivial layers
    # have five or more vertices but no D_5-fixed vertex.
    if min(v.bit_count() for v in S) in (1, 2):
        return False
    if max(v.bit_count() for v in S) in (3, 4):
        return False
    # Integer coordinates on the reflection projection of 2H.
    center = (1, 2, 2)
    fibers = defaultdict(set)
    for v in S:
        b = B[v]
        fibers[(2*b[0], 2*(b[1]+b[4]), 2*(b[2]+b[3]))].add(v)
    pts = sorted(set(fibers) | {center})
    U = np.array(pts, dtype=np.int64)
    A = facets(U)
    E = U @ A[:, :-1].T + A[:, -1]
    faces = {frozenset(range(len(U)))}
    for col in E.T:
        F = frozenset(np.flatnonzero(col == 0))
        faces |= {q & F for q in faces}
    for f in faces:
        if pts.index(center) in f:
            continue
        lift = set().union(*(fibers[pts[i]] for i in f))
        if len(lift) >= 3 and not any(B[v][1] == B[v][4] and B[v][2] == B[v][3]
                                      for v in lift):
            return False
    return True

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c
def factors(lengths):
    return reduce(mul, ([1]+[0]*(n-1)+[-1] for n in lengths), [1])
def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f
def divpoly(f, h):
    f = trim(f[:])
    q = [0]*max(0, len(f)-len(h)+1)
    while len(f) >= len(h):
        j = len(f)-len(h)
        q[j] = f[-1] // h[-1]
        for i, x in enumerate(h):
            f[i+j] -= q[j]*x
        trim(f)
    return trim(q), f

def numerator(S):
    constant_only = not S - {0,31}
    if not constant_only:
        F = facets([(1,)*5] + [tuple(2*a for a in B[v]) for v in sorted(S)])
    pol = []
    counts = []
    for cycles, order in [((0,1,2,3,4), 1), ((0,0,0,0,0), 5), ((0,1,2,2,1), 2)]:
        n = len(set(cycles))
        dfix = n + 1
        den_lengths = [1,1] + [cycles.count(j) for j in range(n)]
        if constant_only:
            dfix = 1 + bool(S)
            den_lengths = [1]*(dfix+1)
            order = 1
        # The fixed Ehrhart quasipolynomial has degree dfix and period
        # dividing order. These values determine every constituent.
        size = order*(dfix+1)
        N = []
        partial = 0
        for m in range(max(size, 3)):
            if constant_only:
                endpoints = [1] + [2*B[v][0] for v in S]
                lo, hi = m*min(endpoints), m*max(endpoints)
                h = hi//2 - (lo+1)//2 + 1
            else:
                Y = np.array(list(product(range(m+1), repeat=n)), dtype=np.int64)
                Y = 2*Y[:, cycles]
                h = int(np.count_nonzero(np.all(Y @ F[:, :-1].T + m*F[:, -1] <= 0,
                                                axis=1)))
            # Integer level z has section (m-|z|)H + max(0,z)*1.
            N.append(h + 2*partial)
            partial += h
        counts.append((N[1], N[2]))
        rawden = factors([order]*(dfix+1))
        rawnum = mul(N[:size], rawden)[:size]
        q, rem = divpoly(mul(rawnum, factors(den_lengths)), rawden)
        assert not rem, (S, cycles, "nonpolynomial", rem)
        pol.append(q)
    mult = []
    for i in range(max(map(len, pol))):
        e, r, s = (q[i] if i < len(q) else 0 for q in pol)
        numer = (e+4*r-5*s, e+4*r+5*s, 2*(e-r))
        assert not any(x % 10 for x in numer)
        mult.append(tuple(x//10 for x in numer))
    return tuple(mult), tuple(zip(*counts))

profiles = defaultdict(list)
for mask in range(256):
    R = tuple(x for j,x in enumerate(reps) if mask >> j & 1)
    S = set().union(*(orbs[x] for x in R))
    if passes(S):
        coeffs, rows = numerator(S)
        profiles[coeffs].append(R)
        if len(seed.symmetric_difference(R)) <= 2 or any(min(a) < 0 for a in coeffs):
            print("nearest repair or negative:", R, "N1,N2", rows, "coefficients", coeffs)
print("All exact full profiles, coefficients ordered (sign,trivial,each 2D):")
for coeffs, selections in profiles.items():
    print(selections, ":", coeffs)
print("valid selections:", sum(map(len, profiles.values())),
      "noneffective:", sum(len(rs) for q,rs in profiles.items() if any(min(a)<0 for a in q)))
```
