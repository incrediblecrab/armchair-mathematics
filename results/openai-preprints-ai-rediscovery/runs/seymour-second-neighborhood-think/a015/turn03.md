```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import itertools
import math
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
rng = np.random.default_rng(625801)
pairs = [(0, 1), (0, 2), (1, 2)]
bits = [[d for d in range(3) if m >> d & 1] for m in range(8)]
prod = [[sum(1 << d for d in {(a+b) % 3 for a in bits[m] for b in bits[n]})
         for n in range(8)] for m in range(8)]

def quotient3(A):
    Q = np.empty((3, 3), dtype=int)
    for i, j in itertools.product(range(3), repeat=2):
        t = int(A[i, j])
        for k in range(3):
            t |= prod[A[i, k]][A[k, j]]
        Q[i, j] = 2 * len(bits[A[i, j]]) - len(bits[t])
    return Q

def posnull(Q):
    for i, j in pairs:
        x = np.cross(Q[i], Q[j])
        if np.any(x):
            if x[0] < 0:
                x = -x
            if np.min(x) > 0 and not np.any(Q @ x):
                return x // math.gcd(*map(int, x))
            return None
    return None

def base():
    A = np.zeros((3, 3), dtype=int)
    for i in range(3):
        A[i, i] = (0, 2, 4)[rng.integers(3)]
    for i, j in pairs:
        for d, s in enumerate(rng.integers(3, size=3)):
            if s == 1:
                A[i, j] |= 1 << d
            if s == 2:
                A[j, i] |= 1 << ((-d) % 3)
    return A

# The old vertices represent (layer, element of S3). Left multiplication
# by a transposition swaps 2*t and 2*t+1. A right rotation d sends label
# a to a+d; a right reflection with parameter d sends a to -a-d.
def graph(A, edit):
    i0, j0, d0, replace = edit
    F = np.zeros((18, 18), dtype=np.int16)
    for i, j in itertools.product(range(3), repeat=2):
        for a, b in itertools.product(range(3), range(2)):
            u = 6*i + 2*a + b
            for d in bits[A[i, j]]:
                if not (replace and (i, j, d) == (i0, j0, d0)):
                    F[u, 6*j + 2*((a+d) % 3) + b] = 1
            if (i, j) == (i0, j0):
                F[u, 6*j + 2*((-a-d0) % 3) + 1-b] = 1
    assert not np.any(F * F.T)
    return F

def strong(F):
    S = F.astype(bool) | np.eye(len(F), dtype=bool)
    for _ in range(5):
        S = S @ S
    return S.all()

def signed(F):
    return 2*F - ((F + F @ F) > 0).astype(np.int16)

# Select connected lifts of balanced nine-vertex seeds. The floating
# rank and score only order the search; neither is used in a certificate.
pool = []
oldkeys, newkeys = set(), set()
for trial in range(24000):
    A = base()
    if not any(A[i, j] and A[j, i] for i, j in pairs):
        continue
    Q = quotient3(A)
    x = posnull(Q)
    if x is None:
        continue
    y = posnull(Q.T)
    if y is None:
        continue
    key = min(tuple((int(Q[i, j]), len(bits[A[i, j]])) for i in p for j in p)
              for p in itertools.permutations(range(3)))
    if key in oldkeys:
        continue
    oldkeys.add(key)
    for i, j in itertools.permutations(range(3), 2):
        edits = [(i, j, 0, False)] + [(i, j, d, True) for d in bits[A[i, j]]]
        for edit in edits:
            F = graph(A, edit)
            if not strong(F):
                continue
            M = signed(F)
            R = M[::6].reshape(3, 3, 6).sum(axis=2)
            rank = np.linalg.matrix_rank(M)
            sig = (key, tuple(R.flat), rank, edit[3])
            if sig in newkeys:
                continue
            newkeys.add(sig)
            deficit = -int(y @ R @ x) / int(y.sum() * x.sum())
            pool.append((deficit, -rank, float(rng.random()), A.copy(), edit, F))
    if len(oldkeys) >= 55:
        break
assert pool
# Alternate between adding a bridge and changing the parity of an old offset.
groups = [sorted((p for p in pool if p[4][3] == flag), key=lambda p:p[:3])
          for flag in (False, True)]
queue = [p for z in itertools.zip_longest(*groups) for p in z if p is not None]
print("connected seeds scheduled:", len(queue), flush=True)

digits = (np.arange(3**9)[:, None] // (3**np.arange(9))[None, :]) % 3
P = (digits == 1).astype(np.int16)
C = (digits == 2).astype(np.int16)

def matrices(F):
    T = (F + F @ F > 0).astype(np.int16)
    assert np.array_equal(F, F[np.arange(18)^1][:, np.arange(18)^1])
    N = F[::2].reshape(9, 9, 2).sum(axis=2, dtype=np.int16)
    R = T[::2].reshape(9, 9, 2).sum(axis=2, dtype=np.int16)
    B = np.zeros((len(P), 10, 10), dtype=np.int16)
    # A formerly unreached old target becomes a second neighbor exactly
    # when the source is a parent and the target a child of the new vertex.
    B[:, :9, :9] = 2*N - R - P[:, :, None]*C[:, None, :]*(2-R)
    B[:, :9, 9] = P - (1-P)*((P @ N.T) > 0)
    B[:, 9, :9] = 2*(C - (1-C)*((C @ N) > 0))
    return B

def literal(F, code):
    G = np.zeros((19, 19), dtype=np.int16)
    G[:18, :18] = F
    G[:18, 18] = np.repeat(P[code], 2)
    G[18, :18] = np.repeat(C[code], 2)
    return G

def integer_ray(v):
    f = [Fraction(float(t)).limit_denominator(1000000) for t in v]
    L = math.lcm(*(t.denominator for t in f))
    a = [int(L*t) for t in f]
    g = math.gcd(*a)
    assert g > 0
    a = [t//g for t in a]
    assert min(a) >= 0 and 2*sum(a) < 2**61
    return np.array(a, dtype=np.int64)

seen_duals = {}
def search(F):
    B = matrices(F)
    for code in (0, 1789, 6921, 15557, len(B)-1):
        H = signed(literal(F, code))
        h = H[np.r_[np.arange(0, 18, 2), 18]]
        assert np.array_equal(h[:, :18].reshape(10, 9, 2).sum(2), B[code, :, :9])
        assert np.array_equal(h[:, 18], B[code, :, 9])
    ids = np.arange(len(B))
    count = 0
    def cover(y):
        nonlocal ids, count
        supp = np.flatnonzero(y)
        if not len(ids):
            return
        val = sum(int(y[i]) * B[ids, i, :].astype(np.int64) for i in supp)
        keep = (val > 0).any(1)
        n = len(ids) - int(keep.sum())
        if n:
            count += 1
            ids = ids[keep]
            key = tuple(map(int, y))
            seen_duals[key] = seen_duals.get(key, 0) + n
    for y in np.eye(10, dtype=int):
        cover(y)
    cover(np.ones(10, dtype=int))
    cover(np.r_[np.ones(9, dtype=int), 0])
    for key in sorted(seen_duals, key=seen_duals.get, reverse=True)[:96]:
        cover(np.array(key, dtype=np.int64))
    while len(ids):
        if time.monotonic()-start > 248:
            return len(B)-len(ids), count, None
        code = int(rng.choice(ids))
        H = B[code].astype(np.int64)
        res = linprog(np.zeros(10), A_ub=H.T, b_ub=np.zeros(10),
                      A_eq=np.ones((1, 10)), b_eq=[1], bounds=(0, None))
        if res.success:
            y = integer_ray(res.x)
            assert max(y @ H) <= 0 and max(y) > 0
            cover(y)
        else:
            assert res.status == 2, res.message
            primal = linprog(np.ones(10), A_ub=-H, b_ub=-np.ones(10),
                             bounds=(1, None))
            assert primal.success, primal.message
            w = integer_ray(primal.x)
            weights = np.r_[np.repeat(w[:9], 2), w[9]]
            G = literal(F, code)
            gaps = signed(G) @ weights
            assert np.min(weights) > 0 and np.min(gaps) > 0
            hit = ([list(map(int, np.flatnonzero(row))) for row in G],
                   list(map(int, weights)), list(map(int, gaps)))
            return len(B)-len(ids), count, hit
    return len(B), count, None

done = total = 0
for _, _, _, A, edit, F in queue:
    if time.monotonic()-start > 244:
        break
    n, c, hit = search(F)
    total += n
    if hit is not None:
        print("HIT: adjacency lists, integer clone counts, exact gaps:", hit, flush=True)
        break
    if n == 3**9:
        done += 1
        if done <= 4 or done % 100 == 0:
            print("full family", done, "rotation masks", A.tolist(),
                  "reflection edit (i,j,d,replace)", edit, "dual vectors used", c, flush=True)
    else:
        break
print("fully excluded connected seeds:", done,
      "attachment instances excluded by checked integer duals:", total,
      "different dual vectors used:", len(seen_duals), flush=True)
```
