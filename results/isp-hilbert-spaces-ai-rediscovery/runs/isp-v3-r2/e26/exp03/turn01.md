```python
import numpy as np
import sympy as sp
from scipy.optimize import linprog

def bond(j):
    q, k = j + 1, 0
    while q % 3 == 0:
        q //= 3
        k += 1
    return sp.Rational(1 if q % 3 == 1 else -1, 2**(3**k))

def section(d):
    W = sp.zeros(d)
    for j in range(d - 1):
        W[j + 1, j] = bond(j)
    # The wrap coefficient is the Haar mean on the last cylinder: zero.
    return W

W = section(3)
B = sp.diag(1, -1, -1)
assert W*B - B*W == sp.eye(3)[:, 1] * sp.eye(3)[:, 0].T
assert max(abs(x) for x in W) == sp.Rational(1, 2)
print("d=3: exact certificate; optimal norm 1 by 1 <= 2 ||W|| ||B||.")

def experiment(n):
    d = 3*n
    W = section(d)
    # For rank-one commutator u v*, tr(W^k u v*)=0 for every k.
    # If max supp(v) >= min supp(u), their difference gives a moment
    # with exactly one nonzero term. Thus max supp(v) < min supp(u).
    # At most n+1 eligible sites in total can contribute to the two pins.
    # The largest common pin is sqrt((n+1)/(2n)); equality fixes these legs
    # up to phase, by equality in Cauchy-Schwarz.
    s = n//2
    D = sp.Matrix(n, n, lambda i,j: sp.Rational(int(i >= s and j <= s), s+1))
    R = sp.zeros(d)
    for i in range(n):
        for j in range(n):
            R[3*i+1, 3*j] = D[i,j]

    # Averaging over the order-three grading preserves the equation and
    # cannot increase the norm. In residue order B=diag(C+2D,C,C).
    # A includes EVERY internal carry, including the depth-two carries.
    A = W.extract(range(0,d,3), range(2,d,3))
    C = sp.zeros(n)
    for j in range(n-1):
        C[:,j+1] = A*C[:,j]/A[j+1,j] - 2*D[:,j+1]
    assert A*C == (C+2*D)*A
    B = sp.zeros(d)
    for r, block in enumerate([C+2*D, C, C]):
        for i in range(n):
            for j in range(n):
                B[3*i+r,3*j+r] = block[i,j]
    assert W*B - B*W == R

    # All other C differ by a polynomial in the single Jordan block A.
    # Real coefficients suffice by averaging with complex conjugation.
    basis = []
    for k in range(n):
        M = A**k
        basis.append(np.array(M / max(abs(v) for v in M), dtype=float))
    basis = np.array(basis)
    offsets = [np.array(X, dtype=float) for X in (C, C+2*D)]

    # Cutting-plane minimization of max(||C||, ||C+2D||). Each cut is a
    # necessary scalar inequality; the best evaluated iterate is feasible.
    rows, rhs = [], []
    for k, M in enumerate(basis):
        i,j = np.unravel_index(np.abs(M).argmax(), M.shape)
        for sign in (-1,1):
            rows.append(np.r_[sign*basis[:,i,j], -1])
            rhs.append(-sign*offsets[0][i,j])
    upper = np.inf
    for it in range(600):
        lp = linprog(np.r_[np.zeros(n),1], A_ub=rows, b_ub=rhs,
                     bounds=[(None,None)]*n+[(1,None)], method='highs')
        if not lp.success:
            raise RuntimeError(lp.message)
        lower = lp.fun
        F = np.einsum('k,kij->ij', lp.x[:-1], basis)
        vals = []
        for O in offsets:
            U,S,Vh = np.linalg.svd(O+F, full_matrices=False)
            l,r = U[:,0], Vh[0,:]
            vals.append(S[0])
            rows.append(np.r_[np.einsum('i,kij,j->k',l,basis,r),-1])
            rhs.append(-(l@O@r))
        upper = min(upper,max(vals))
        if upper-lower < 2e-6*upper:
            break
    print(f"d={d}: maximal common pin squared={sp.Rational(s+1,n)}, "
          f"exact feasible commutator checked; numerical min-norm bracket "
          f"[{lower:.8g}, {upper:.8g}] ({it+1} LPs)")

for n in (1,3,9):
    experiment(n)
```
