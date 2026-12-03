```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(731902)
D = 16384
pairs = lambda k: list(it.combinations(range(k), 2))
core = np.array([[int((i-j) % 7 not in (0, 1, 6)) for j in range(7)]
                 for i in range(7)], dtype=np.int64)
tri = [sum(1 << i for i in q) for q in it.combinations(range(7), 3)
       if all(core[i, j] for i, j in it.combinations(q, 2))]
masks = [m for m in range(128) if all(m & q != q for q in tri)]
bits = np.array([[(m >> i) & 1 for i in range(7)] for m in masks])
indep = [not any(core[i, j] and (m >> i & 1) and (m >> j & 1)
                 for i, j in pairs(7)) for m in range(128)]

def start(t, density):
    A = np.zeros((t, t), dtype=np.int64)
    A[:7, :7] = core
    free = [(i, j) for i, j in pairs(t) if j >= 7]
    for h in rng.permutation(len(free)):
        i, j = free[h]
        common = np.flatnonzero(A[i] & A[j])
        if rng.random() < density and not A[np.ix_(common, common)].any():
            A[i, j] = A[j, i] = 1
    return A

def factors(A, w):
    v = np.sqrt(w)
    lam, U = np.linalg.eigh(v[:, None] * A * v)
    def rounded(a):
        return np.rint(D * U * np.sqrt(np.maximum(a, 0)) / v[:, None]).astype(np.int64)
    return rounded(lam), rounded(-lam)

def edge_opt(A, w, Z):
    # Enumerate the graph on the new types. For each such graph, optimize
    # their core neighborhoods, with exact integer branch bounds.
    t, k = len(w), len(w)-7
    C = (Z @ Z.T) * w[:, None] * w
    assert int(np.max(np.abs(Z)))**2 * t * int(max(w))**2 * t*t < 2**63
    scores = bits @ C[:7, 7:]
    choices = [sorted(zip(scores[:, a].tolist(), masks), reverse=True) for a in range(k)]
    tail = [0]*(k+1)
    for a in reversed(range(k)):
        tail[a] = tail[a+1] + choices[a][0][0]
    ep = pairs(k)
    incumbent = sum(int(C[i, j]) for i, j in pairs(t) if j >= 7 and A[i, j])
    answer = A
    outer = []
    for f in range(1 << len(ep)):
        E = [e for b, e in enumerate(ep) if f >> b & 1]
        outer.append((sum(int(C[7+i, 7+j]) for i, j in E), E))
    for base, E in sorted(outer, reverse=True):
        if base + tail[0] <= incumbent:
            continue
        prev = [[i for i in range(a) if (i, a) in E] for a in range(k)]
        triangles = [[(i, j) for i, j in it.combinations(prev[a], 2) if (i, j) in E]
                     for a in range(k)]
        def visit(a, value, used):
            nonlocal incumbent, answer
            if value + tail[a] <= incumbent:
                return
            if a == k:
                incumbent = value
                answer = np.zeros_like(A)
                answer[:7, :7] = core
                for b, m in enumerate(used):
                    answer[:7, 7+b] = answer[7+b, :7] = [(m >> i) & 1 for i in range(7)]
                for i, j in E:
                    answer[7+i, 7+j] = answer[7+j, 7+i] = 1
                return
            for s, m in choices[a]:
                if value + s + tail[a+1] <= incumbent:
                    break
                if all(indep[m & used[i]] for i in prev[a]) and all(
                    not (m & used[i] & used[j]) for i, j in triangles[a]
                ):
                    visit(a+1, value+s, used+[m])
        visit(0, base, [])
    return answer

def allocate(x, n):
    t = len(x)
    y = np.maximum(0, x - 1/n)
    y = y * ((n-t)/y.sum()) if y.sum() else np.full(t, (n-t)/t)
    a = np.floor(y).astype(np.int64) + 1
    a[np.argsort(-(y-np.floor(y)))[:n-int(a.sum())]] += 1
    assert min(a) >= 1 and sum(a) == n
    return a

def improve_weights(A, w):
    n, t = int(sum(w)), len(w)
    def objective(x):
        v = np.sqrt(x)
        l, U = np.linalg.eigh(v[:, None]*A*v)
        h = np.maximum(l, 0)**2
        return -h.sum(), -2*((U*U) @ h)/x
    res = minimize(objective, w/n, jac=True, method="SLSQP",
                   bounds=[(1/n, 1)]*t,
                   constraints=[dict(type="eq", fun=lambda x: x.sum()-1,
                                     jac=lambda x: np.ones(t))],
                   options=dict(ftol=1e-12, maxiter=100))
    w2 = allocate(res.x, n)
    return (w2 if objective(w2/n)[0] < objective(w/n)[0]-1e-14 else w), res.success

def exact_bounds(A, w, Z, Y):
    W = w.astype(object)
    AW = A * W[:, None] * W
    def lq(V):
        V = V.astype(object)
        H = V.T @ (W[:, None]*V)
        return int((AW*(V @ V.T)).sum()), int((H*H).sum())
    l, q = lq(Z)
    b, c = lq(Y)
    n = int(w.sum())
    lower = Fraction(9*max(0, l)**2, 4*n*n*q) if q else Fraction(0)
    # Upper bound from ||A_blowup + YY^T/D^2||_F^2; Y is repeated by bag.
    upper = Fraction(9*(int(AW.sum())*D**4 + 2*b*D**2 + c), 4*n*n*D**4)
    assert lower <= upper
    if l > 0 and 9*l*l > 4*n*n*q:
        assert all(sum(A[i,j] for i,j in it.combinations(s,2)) <= 5
                   for s in it.combinations(range(len(w)),4))
        print("HIT", [(i,j) for i,j in pairs(len(w)) if A[i,j]], w.tolist(),
              Z.tolist(), "L,Q,n", l, q, n, flush=True)
        raise SystemExit
    return lower, upper

print("core triangles, allowed neighborhoods:", len(tri), len(masks), flush=True)
for t in (8, 9, 10):
    for mult in (3, 12, 120):
        n = mult*t
        lo = hi = Fraction(0)
        seen = set()
        added = deleted = failures = 0
        for rep in range(24):
            A = start(t, (0.50, 0.80, 1.0)[rep % 3])
            w = allocate(rng.dirichlet(np.full(t, (0.5, 2, 10)[rep % 3])), n)
            for step in range(6):
                Z, Y = factors(A, w)
                state = (A.tobytes(), w.tobytes())
                if state not in seen:
                    seen.add(state)
                    lb, ub = exact_bounds(A, w, Z, Y)
                    lo, hi = max(lo, lb), max(hi, ub)
                if step == 5:
                    break
                B = edge_opt(A, w, Z)
                added += int((B>A).sum())//2
                deleted += int((B<A).sum())//2
                v, success = improve_weights(B, w)
                failures += not success
                if np.array_equal(A, B) and np.array_equal(v, w):
                    break
                A, w = B, v
        scale = 10**8
        print("types,n,distinct,edges_added,edges_deleted,weight_solver_warnings:",
              t, n, len(seen), added, deleted, failures,
              "exact enclosure for max 9s+/(4n^2), units 1e-8:",
              int(lo*scale), -((-hi*scale)//1), flush=True)
```
