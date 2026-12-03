```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import shutil
from fractions import Fraction
from importlib.util import find_spec

import numpy as np
from scipy.optimize import linprog

print("enumeration/SDP tools:",
      {k: bool(find_spec(k)) for k in ("pynauty", "igraph", "cvxpy", "clarabel", "scs")},
      {k: shutil.which(k) for k in ("geng", "nauty-geng", "labelg", "nauty-labelg")},
      flush=True)

def decode(mask, n):
    E = np.zeros((n, n), dtype=int)
    for k, (i, j) in enumerate(it.combinations(range(n), 2)):
        E[i, j] = E[j, i] = (mask >> k) & 1
    return E

def encode(E):
    return sum(int(E[i, j]) << k
               for k, (i, j) in enumerate(it.combinations(range(len(E)), 2)))

def clique_masks(E, k):
    return [sum(1 << i for i in S) for S in it.combinations(range(len(E)), k)
            if all(E[i, j] for i, j in it.combinations(S, 2))]

def avoids(n, forbidden):
    s = np.arange(1 << n)
    good = np.ones(len(s), dtype=bool)
    for h in forbidden:
        good &= (s & h) != h
    return good

def hard(E):
    n = len(E)
    a, b, c = [avoids(n, clique_masks(E, k)) for k in (2, 3, 4)]
    return not (np.any(a & c[::-1]) or np.any(b & b[::-1]))

def extensions(base):
    H = decode(base, 11)
    assert clique_masks(H, 4) and not clique_masks(H, 5)
    if not hard(H):
        return []
    legal = avoids(11, clique_masks(H, 4))
    old_rows = {sum(int(z) << i for i, z in enumerate(row)) for row in H}
    pools = [[], []]
    for h in np.flatnonzero(legal):
        h = int(h)
        if h in old_rows or h.bit_count() < 5:
            continue
        extendible = any(not (h >> i & 1) and legal[h | (1 << i)] for i in range(11))
        pools[int(extendible)].append(h)
    print("base", hex(base), "eligible new columns (maximal, nonmaximal)",
          [len(p) for p in pools], flush=True)
    ans = []
    for pool in pools:
        if not pool:
            continue
        h = max(pool, key=lambda s: (s.bit_count(), -s))
        E = np.zeros((12, 12), dtype=int)
        E[:11, :11] = H
        E[11, :11] = E[:11, 11] = [(h >> i) & 1 for i in range(11)]
        assert hard(E) and clique_masks(E, 4) and not clique_masks(E, 5)
        ans.append((h, E))
    return ans

def test(E, replacements, rounds=48):
    n = len(E)
    I, J = np.triu_indices(n)
    t = slice(n, n + len(I))
    p = n + len(I) + 1
    def row():
        return np.zeros(p)
    def bil(u, v):
        return u[I]*v[J] + (I != J)*u[J]*v[I]

    # Homogeneous relaxation: sum x <= 1 includes zero and has the
    # same positive optimum as sum x = 1. This avoids infeasible LPs.
    A, eq, tags = [], [], []
    def add(r, tag):
        A.append(r)
        tags.append(tag)
    r = row()
    r[:n] = 1
    add(r, "mass")
    eye = np.eye(n)
    for i, a in enumerate(E):
        r = row()
        r[t], r[-1] = bil(a, a), -1
        eq.append(r)
        r = row()
        r[t], r[i] = -bil(eye[i], a), 0.75
        add(r, "diagonal TE")

    seen_psd = set()
    def psd(q, side):
        # q is an integer vector; division by 256 is exact in binary.
        q = np.asarray(q, dtype=int)
        if q[np.flatnonzero(q)[0]] < 0:
            q = -q
        key = (side, tuple(q))
        if key in seen_psd:
            return False
        seen_psd.add(key)
        v = q / 256
        r = row()
        if side == 0:
            r[t] = -bil(v, v)
        else:
            r[t], r[:n] = bil(v, v), -v*v
        add(r, "PSD")
        return True

    for side in (0, 1):
        for i in range(n):
            psd(256*eye[i], side)
            for j in range(i):
                for sign in (-1, 1):
                    psd(256*(eye[i] + sign*eye[j]), side)

    ids = np.flatnonzero(avoids(n, clique_masks(E, 4)))
    U = ((ids[:, None] >> np.arange(n)) & 1).astype(float)
    eligible = U == 0
    repl_seen = set()
    obj = row()
    obj[-1] = 1
    lo = np.zeros(p, dtype=int)
    lo[n + np.flatnonzero(I != J)] = -1
    bounds = list(zip(lo, np.ones(p, dtype=int)))

    def rational_upper(sol, M, H):
        # Reconstruct a rational LP dual. Charge its entire residual to
        # the rigorous variable box, so no numerical tolerance proves a bound.
        D, Q = 1 << 16, 1 << 30
        lm = [max(0, round(-float(y)*Q)) for y in sol.ineqlin.marginals]
        mu = [round(-float(y)*Q) for y in sol.eqlin.marginals]
        res = [int(c)*D*Q for c in obj]
        for mat, mult in ((M, lm), (H, mu)):
            for a, y in zip(mat, mult):
                if not y:
                    continue
                z = np.rint(D*a).astype(np.int64)
                assert np.array_equal(z, D*a)
                for j in np.flatnonzero(z):
                    res[j] -= y*int(z[j])
        num = D*lm[0] + sum(max(v, int(l)*v) for l, v in zip(lo, res))
        return Fraction(num, D*Q), sum(y > 0 and tag == "replacement"
                                        for y, tag in zip(lm, tags))

    best, used, steps = Fraction(1), 0, 0
    for steps in range(1, rounds + 1):
        M, H = np.array(A), np.array(eq)
        rhs = np.zeros(len(M))
        rhs[0] = 1
        sol = linprog(-obj, A_ub=M, b_ub=rhs, A_eq=H, b_eq=np.zeros(n),
                      bounds=bounds, method="highs-ds")
        if not sol.success:
            raise RuntimeError(sol.message)
        ub, active = rational_upper(sol, M, H)
        if ub < best:
            best, used = ub, active
        if best <= Fraction(9, 16):
            break
        T = np.empty((n, n))
        T[I, J] = T[J, I] = sol.x[t]
        added = 0
        for side, mat in enumerate((T, np.diag(sol.x[:n])-T)):
            w, V = np.linalg.eigh(mat)
            for q in V[:, w < -1e-8].T:
                added += psd(np.rint(256*q), side)
        if replacements:
            Z = U @ (T @ E)
            for i in range(n):
                b = np.where(eligible[:, i], np.abs(Z[:, i]), -1).argmax()
                if abs(Z[b, i]) <= sol.x[-1] + 1e-9:
                    continue
                sign = 1 if Z[b, i] >= 0 else -1
                key = (i, int(ids[b]), sign)
                if key not in repl_seen:
                    repl_seen.add(key)
                    r = row()
                    r[t], r[-1] = sign*bil(U[b], E[i]), -1
                    add(r, "replacement")
                    added += 1
        if not added:
            break
    return {"rational_upper": str(best), "excludes": best <= Fraction(9, 16),
            "LPs": steps, "replacement_cuts": len(repl_seen), "used_in_dual": used}

for base in (0x7e51ddb5f779f6, 0x3eb5dfbf9fe3f0, 0x7e2d7dc76eeeef):
    for h, E in extensions(base):
        print("actual 12-mask", hex(encode(E)), "new column", hex(h),
              "edges", int(E.sum()//2), flush=True)
        for strengthened in (False, True):
            print("replacements", strengthened, test(E, strengthened), flush=True)
```
