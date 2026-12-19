```python
from itertools import product
from math import gcd, isqrt
from functools import reduce
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog

def radical_coeffs(expr):
    out = {}
    for term in sp.Add.make_args(sp.expand(expr)):
        c, root = term.as_coeff_Mul()
        r = root**2
        assert c.is_Rational and r.is_Integer and r > 0
        out[int(r)] = out.get(int(r), 0) + c
    return out

def lower(coeffs):
    D = 10**32
    total = 0
    for r, c in coeffs.items():
        lo = isqrt(r * D**2)
        hi = lo + int(lo**2 != r * D**2)
        total += c * sp.Rational(lo if c >= 0 else hi, D)
    return total

def settings(c, d, h, q):
    W = sp.diag(c, d) / h
    us, vs = [], []
    for x, y in [(1, 0), (1, 1), (3, 4), (3, -4)][:q]:
        e, f = sp.Matrix([x, y]), sp.Matrix([-y, x])
        p, t = W*e, W*f
        a, b = sp.sqrt(p.dot(p)), sp.sqrt(t.dot(t))
        us.extend([p/a, t/b])
        vs.extend([(a*e+b*f)/(x*x+y*y), (a*e-b*f)/(x*x+y*y)])
    assert all(sp.expand(v.dot(v)-1) == 0 for v in us+vs)
    U, V = [sp.Matrix.hstack(*rows).T for rows in (us, vs)]
    Z = (U*W*V.T).applyfunc(sp.expand)
    for i in range(0, 2*q, 2):
        assert sp.expand(Z[i,i]+Z[i,i+1]+Z[i+1,i]-Z[i+1,i+1]) == 2
    return U, V, Z

def face(q):
    n = 2*q
    S = np.array(list(product((-1,1), repeat=n)), dtype=int)
    S1 = S[S[:,0] == 1]
    F = np.kron(np.eye(q, dtype=int), [[1,1],[1,-1]])
    si, ti = np.where((S1 @ F @ S.T) == 2*q)
    vertices = (S1[si,:,None]*S[ti,None,:]).reshape(len(si), -1)
    A = np.vstack([np.ones(len(si), dtype=int), vertices.T])
    assert len(si) == 8**q//2
    return A, F, S1

def test(c, d, h, q):
    U, V, Z = settings(c, d, h, q)
    A, F, S1 = face(q)
    z = [sp.S.One, *Z]
    coeffs = [radical_coeffs(e) for e in z]
    roots = sorted(set().union(*coeffs))
    R = sp.Matrix([[row.get(r, 0) for r in roots] for row in coeffs])
    zf = np.array([float(e) for e in z])
    print("case", (c,d,h), "rectangles", q, "vertices", A.shape[1],
          "radicands", roots, flush=True)
    opt = dict(primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-9)
    rng = np.random.default_rng(20261204)
    for attempt in range(4):
        res = linprog(rng.random(A.shape[1]), A_eq=A, b_eq=zf,
                      bounds=(0,None), method="highs-ds", options=opt)
        if res.status == 2:
            break
        if not res.success:
            raise RuntimeError(res.message)
        I = np.flatnonzero(res.x > 1e-10)
        B = sp.Matrix(A[:,I].tolist())
        piv = qr(A[:,I].T.astype(float), pivoting=True, mode="economic")[2][:len(I)].tolist()
        try:
            weights = B[piv,:].inv(method="DM") * R[piv,:]
        except sp.matrices.exceptions.NonInvertibleMatrixError:
            continue
        if B*weights != R:
            continue
        lbs = [lower(dict(zip(roots, weights.row(i)))) for i in range(len(I))]
        if min(lbs) > 0:
            print("EXACT LOCAL; support indices (0-based):", I.tolist())
            print("support size", len(I), "every weight >=",
                  sp.floor(10**15*min(lbs))/sp.Integer(10**15),
                  "; all entries and normalization reconstructed exactly", flush=True)
            return
    else:
        print("No exact primal certificate recovered", flush=True)
        return

    # Maximize <H,Z>-b subject to <H,D> <= b on the face and |H_ij| <= 1.
    C = A[1:,:].T
    dual = linprog(np.r_[-zf[1:], 1.0], A_ub=np.c_[C,-np.ones(len(C))],
                   b_ub=np.zeros(len(C)), bounds=[(-1,1)]*len(Z)+[(None,None)],
                   method="highs-ds", options=opt)
    if not dual.success:
        raise RuntimeError(dual.message)
    for den in [1,2,3,4,6,12,60,10**3,10**5,10**8]:
        hh = np.rint(den*dual.x[:-1]).astype(np.int64)
        g = reduce(gcd, map(abs, map(int, hh)), 0)
        if not g:
            continue
        hh //= g
        b = int((C@hh).max())
        gap = sp.expand(sum(int(k)*v for k,v in zip(hh,Z))-b)
        if lower(radical_coeffs(gap)) <= 0:
            continue
        k = (int(abs(hh).sum())-b)//4+1
        M = hh.reshape(F.shape)+k*F
        beta = int(abs(S1@M).sum(axis=1).max())
        assert beta == b+2*q*k
        P = U.T*sp.Matrix(M.tolist())*V
        norm2 = sp.expand(sum(e**2 for e in P))
        assert lower(radical_coeffs(norm2-beta**2)) > 0
        print("EXACT COUNTEREXAMPLE; H =", hh.reshape(F.shape).tolist(),
              "b =", b, "projected gap =", gap, "k =", k)
        print("M =", M.tolist(), "beta_C =", beta, "Frobenius squared =", norm2,
              flush=True)
        return
    print("No exact separator recovered", flush=True)

for triple in [(4,3,5), (12,5,13)]:
    for q in (3,4):
        test(*triple, q)
```
