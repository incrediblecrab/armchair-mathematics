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
        W[j+1,j] = bond(j)
    return W  # last cylinder has mean zero

W3 = section(3)
B3 = sp.diag(1,-1,-1)
assert W3*B3-B3*W3 == sp.eye(3)[:,1]*sp.eye(3)[:,0].T
print("d=3 certificate exact; 1=||R|| <= 2||W|| ||B|| = ||B||.")

def experiment(n):
    d, s = 3*n, n//2
    W = section(d)
    D = sp.Matrix(n, n, lambda i,j: sp.Rational(1,s+1)
                  if int(i) >= s and int(j) <= s else 0)
    A = W.extract(range(0,d,3),range(2,d,3))
    C = sp.zeros(n)
    for j in range(n-1):
        C[:,j+1] = A*C[:,j]/A[j+1,j] - 2*D[:,j+1]
    assert A*C == (C+2*D)*A
    B, R = sp.zeros(d), sp.zeros(d)
    for i in range(n):
        for j in range(n):
            R[3*i+1,3*j] = D[i,j]
            for r, M in enumerate((C+2*D,C,C)):
                B[3*i+r,3*j+r] = M[i,j]
    assert W*B - B*W == R and R.rank() == 1 and (R.T*R).trace() == 1
    print(f"d={d}: exact feasibility; common normalized pin²={sp.Rational(s+1,n)}")

    # Grading averaging reduces the minimum to min_F max(||C+F||,||C+2D+F||)
    # with F commuting with the one-block nilpotent A. Conjugation averaging
    # permits real F. Normalize each polynomial basis matrix for the LP.
    basis = []
    for k in range(n):
        M = A**k
        basis.append(np.asarray(M/max(abs(x) for x in M),dtype=float))
    basis = np.array(basis)
    O0, O1 = [np.asarray(M,dtype=float) for M in (C,C+2*D)]
    rows, rhs = [], []
    for M in basis:
        i,j = np.unravel_index(abs(M).argmax(),M.shape)
        for t in (1,-1):
            rows.append(np.r_[t*basis[:,i,j],-1])
            rhs.append(-t*O0[i,j])
    upper = np.inf
    for it in range(600):
        lp = linprog(np.r_[np.zeros(n),1],A_ub=rows,b_ub=rhs,
                     bounds=[(None,None)]*n+[(1,None)],method='highs')
        if not lp.success:
            raise RuntimeError(lp.message)
        lower = lp.fun
        F = np.einsum('k,kij->ij',lp.x[:-1],basis)
        vals = []
        for O in (O0,O1):
            U,S,Vh = np.linalg.svd(O+F,full_matrices=False)
            l,r = U[:,0],Vh[0,:]
            vals.append(S[0])
            rows.append(np.r_[np.einsum('i,kij,j->k',l,basis,r),-1])
            rhs.append(-(l@O@r))
        upper = min(upper,max(vals))
        if upper-lower < 2e-6*upper:
            break
    print(f"  numerical min-norm bracket [{lower:.9g}, {upper:.9g}], iterations={it+1}")

    if n >= 9:
        h = n
        V = section(h)**5
        # X=J V J*, J embeds normalized h-cylinders into d-cylinders.
        X = sp.Matrix(d,d,lambda i,j: V[int(i)%h,int(j)%h]/(d//h))
        tr = (X*R).trace()
        # The two defects W_d J-J W_h and J* W_d-W_h J* each have
        # rank <=1 and norm <= 2^{-h}, solely at the coarse wrap bond.
        bound = 2*sp.Rational(1,2**h)*max(abs(x) for x in V)
        print(f"  coarse fifth-power test: trace={tr}, exact ||B|| >= {abs(tr)/bound}")

for n in (1,3,9):
    experiment(n)
```
