```python
import itertools
import math
import time
from functools import reduce

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

def test_block(gid, seconds=205):
    start = time.monotonic()
    n = 10
    A = np.zeros((n, n), dtype=np.int64)
    for j in range(n):
        for i in range(j):
            A[i, j] = A[j, i] = (gid >> (j*(j-1)//2+i)) & 1
    cliques = [s for k in range(1, n+1)
               for s in itertools.combinations(range(n), k)
               if all(A[i, j] for i, j in itertools.combinations(s, 2))]
    omega = max(map(len, cliques))
    assert omega == 3 and A.sum() == 56
    print("ID, edges, omega:", gid, A.sum()//2, omega, flush=True)

    masks = np.array([[(m >> j) & 1 for j in range(n)]
                      for m in range(1 << n)], dtype=np.int64)
    legal = []
    for i in range(n):
        ok = masks[:, i] == 0
        for tri in (s for s in cliques if len(s) == 3):
            ok &= masks[:, tri].sum(axis=1) < 3
        legal.append(masks[ok])

    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    h = len(pairs)
    d = (2+n)*h
    idx = np.zeros((n, n), dtype=int)
    for k, (i, j) in enumerate(pairs):
        idx[i, j] = idx[j, i] = k
    basis = np.eye(d, dtype=np.int64)
    U, X, *Rs = [basis[idx+k*h] for k in range(n+2)]
    R = np.array(Rs)
    w = U.sum(axis=1)
    # R[l] represents w_l sqrt(W) P_+ sqrt(W) / p.
    AR = np.einsum("ik,lkjd->lijd", A, R)
    V = np.array([AR[i, i] for i in range(n)])
    T = A[:, :, None]*V
    diag = np.eye(n, dtype=np.int64)[:, :, None]
    W = diag*w[:, None, :]
    cap = 9*diag[None, :, :, :]*U[:, :, None, :] - 4*R
    lo = np.array([0]*(2*h)+[-3]*(n*h), dtype=int)
    hi = np.array([1]*(2*h)+[3]*(n*h), dtype=int)
    bounds = list(zip(lo, hi))
    # |R[l,i,j]| <= 9/4 by its PSD upper and lower bounds.
    er, eb, ir, ib, elab, ilab = [], [], [], [], [], []
    seen = set()

    def put(row, name, eq=False, rhs=0):
        row = np.asarray(row, dtype=np.int64)
        g = math.gcd(int(np.gcd.reduce(np.abs(row))), abs(rhs))
        if not g:
            return False
        row, rhs = row//g, rhs//g
        # Equality rows are stored as given; inequalities as row*x <= rhs.
        key = (eq, rhs, row.tobytes())
        if key in seen:
            return False
        seen.add(key)
        (er if eq else ir).append(sparse.csr_matrix(row[None, :]))
        (eb if eq else ib).append(rhs)
        (elab if eq else ilab).append(name)
        return True

    def ge(row, name):
        return put(-row, name)

    def form(M, v):
        return np.einsum("i,ijd,j->d", v, M, v)

    put(w.sum(axis=0), ("mass",), True, 1)
    for i in range(n):
        put(X[i].sum(axis=0)-w[i], ("Xrow", i), True)
        put(T[i].sum(axis=0)-w[i], ("Trow", i), True)
        for j in range(i):
            put(V[i, j]-V[j, i], ("Vsym", i, j), True)
        for l in range(n):
            put(A[i] @ AR[l, i]-w[l], ("stationary", l, i), True)
            # H_ii/p >= 1/rho(S) >= 3/2.
            ge(2*AR[l, i, i]-3*U[l, i], ("Hdiag", l, i))
    for m, I in enumerate(masks[1:], 1):
        if I @ A @ I:
            continue
        N = ((I @ A) > 0).astype(np.int64)
        ge(9*form(U, N)-4*((I+N) @ w), ("t_squared", m))
        for l in range(n):
            ge(w[l]-3*(I @ U[l]), ("indmass", l, m))
            ge(9*(N @ U[l])-4*w[l]-6*(I @ U[l]), ("indnbr", l, m))

    def stack(rows):
        return sparse.vstack(rows, format="csr")

    def norm(C):
        return np.maximum(1, np.asarray(abs(C).max(axis=1).toarray()).ravel())

    def exact_certificate(E, b, C, f):
        # Soften every signed row by t, then round the nonnegative dual
        # multipliers. Prove the contradiction by minimizing their exact
        # integer row combination over the original coordinate box.
        D = sparse.vstack([E, -E, C], format="csr")
        rhs = np.r_[b, -b, f].astype(np.int64)
        labels = [("+", a) for a in elab]+[("-", a) for a in elab]+ilab
        sc = norm(D)
        B = sparse.hstack([D.multiply((1/sc)[:, None]),
                           -np.ones((len(sc), 1))], format="csr")
        res = linprog(np.r_[np.zeros(d), 1.], A_ub=B, b_ub=rhs/sc,
                      bounds=bounds+[(0, None)], method="highs")
        if not res.success:
            print("Certificate search failed:", res.message)
            return
        lam = np.maximum(0, -res.ineqlin.marginals/sc)
        for scale in (10**6, 10**9, 10**12, 10**15):
            L = [round(scale*float(t)) for t in lam]
            co = [0]*d
            const = 0
            active = []
            for k, lk in enumerate(L):
                if not lk:
                    continue
                active.append((labels[k], lk))
                const += lk*int(rhs[k])
                for a in range(D.indptr[k], D.indptr[k+1]):
                    co[D.indices[a]] += lk*int(D.data[a])
            minimum = sum(c*int(x if c >= 0 else y)
                          for c, x, y in zip(co, lo, hi))
            if minimum > const:
                used_block = sum(1 for label, _ in active if label[0] == "block")
                print("EXACT EXCLUSION: combined LHS >=", minimum,
                      "but combined RHS =", const, "; active rows =", len(active),
                      "; active new block cuts =", used_block, flush=True)
                print("CERTIFICATE (primitive rows as generated; integer multipliers):",
                      active, flush=True)
                return
        print("Numerical infeasibility only; rounded certificate failed.", flush=True)

    for step in range(65):
        if time.monotonic()-start > seconds:
            print("Time stop, no exclusion certified.", flush=True)
            return
        E, C = stack(er), stack(ir)
        b, f = np.array(eb), np.array(ib)
        se, sc = norm(E), norm(C)
        res = linprog(np.zeros(d), A_eq=E.multiply((1/se)[:, None]),
                      b_eq=b/se, A_ub=C.multiply((1/sc)[:, None]), b_ub=f/sc,
                      bounds=bounds, method="highs")
        if res.status == 2:
            print("Infeasible at separation round", step, flush=True)
            exact_certificate(E, b, C, f)
            return
        if not res.success:
            print(res.message, flush=True)
            return
        x = res.x
        value = lambda M: M @ x
        u, xx, tt, ww = map(value, (U, X, T, W))
        block = np.block([[u+xx-2*tt, 2*xx-2*tt],
                          [2*xx-2*tt, 2*ww+4*xx-2*tt]])
        before = len(ir)

        def psdcuts(M, callback, label):
            ev, evc = np.linalg.eigh((M+M.T)/2)
            for k in np.flatnonzero(ev < -1e-8):
                v0 = evc[:, k]/np.max(abs(evc[:, k]))
                for scale in (2, 5, 15, 50, 200, 1000, 10000):
                    v = np.rint(scale*v0).astype(np.int64)
                    if v @ M @ v < -1e-9:
                        v //= int(np.gcd.reduce(abs(v)))
                        if v[np.flatnonzero(v)[0]] < 0:
                            v = -v
                        ge(callback(v), label+(tuple(map(int, v)),))
                        break

        def block_row(v):
            z, y = v[:n], v[n:]
            return (form(U, z)+form(X, z+2*y)+2*((y*y) @ w)
                    -2*form(T, z+y))
        psdcuts(block, block_row, ("block",))
        newblock = len(ir)-before
        for label, M in [("U", U), ("X", X), ("V", V),
                         ("Rsum", R.sum(axis=0)), ("capsum", cap.sum(axis=0))]:
            psdcuts(value(M), lambda v: form(M, v), (label,))
        for l in range(n):
            for label, M in [("R", R[l]), ("cap", cap[l])]:
                psdcuts(value(M), lambda v: form(M, v), (label, l))
        for i, j in pairs:
            # 4 V_ij^2 <= 9 U_ij X_ij since p >= 4/9.
            MM = np.array([[9*U[i, j], 2*V[i, j]], [2*V[i, j], X[i, j]]])
            psdcuts(value(MM), lambda v: form(MM, v), ("SOC", i, j))
        ar = value(AR)
        weights = value(w)
        for i in range(n):
            scores = legal[i] @ ar[:, i, :].T
            for l, best in enumerate(np.argmax(scores, axis=0)):
                if scores[best, l] > weights[l]+1e-8:
                    N = legal[i][best]
                    mask = sum(int(t) << j for j, t in enumerate(N))
                    ge(w[l]-N @ AR[l, i], ("rewire", l, i, mask))
        print("round", step, "new block/total cuts", newblock, len(ir)-before,
              "floating block minimum", round(float(np.linalg.eigvalsh(block)[0]), 8),
              flush=True)
        if len(ir) == before:
            print("No separation at tolerance; NOT an exclusion or a crossing.")
            print("Relaxed weights:", weights.tolist(), flush=True)
            return

test_block(12608878368396)
```
