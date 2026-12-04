```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import numpy as np
import sympy as sp
from scipy import sparse
from scipy.sparse.linalg import LinearOperator, cg
from scipy.special import zeta

# X_m = W_m/a_m. At the second digit, X_1^* has cube -t I.
f, b, t, k = sp.symbols("f b t k")
U = sp.Matrix([[0, 1, 0], [0, 0, -1], [t, 0, 0]])
I = sp.eye(3)
R = (f*I + b*U)**3 - k*U
C0, C1, C2 = f**3-b**3*t, 3*b*f**2-k, 3*b**2*f
Delta = C1**2-C0*C2
col = sp.Matrix([Delta, -(C0*C1+t*C2**2), -(C0**2+t*C1*C2)])
det = C0**3-t*C1**3+t**2*C2**3+3*t*C0*C1*C2
assert (R - (C0*I+C1*U+C2*U**2)).applyfunc(sp.expand) == sp.zeros(3)
assert (R*col-sp.Matrix([0, 0, det])).applyfunc(sp.expand) == sp.zeros(3, 1)
print("Second-digit mixed-term elimination verified as a polynomial identity.")

# Exact finite-horizon minimization, evaluated numerically.
# On depth-m cylinders, A x = L x ⊗ 1 + B x ⊗ X_m 1 + x ⊗ D_m 1.
# g,q,h are respectively the variance, covariance and variance of the two tail rows.
alpha = 1 + 2*np.log(2)/(3*np.log(3))
coef = lambda j: (-1)**j * (j+1.)**(-alpha)
cut = 14
g = np.zeros(cut+1)
q = np.zeros(cut+1)
h = np.zeros(cut+1)
g[cut] = 2/3
q[cut] = coef(cut)*g[cut]
h[cut] = (2/3)*zeta(2*alpha, cut+1)
for j in reversed(range(cut)):
    eps = 2.**(-2*3**j)
    g[j] = (2+eps**2*g[j+1])/3
    q[j] = coef(j)*g[j]+(eps/3)*q[j+1]
    h[j] = h[j+1]+coef(j)**2*g[j]+2*coef(j)*(eps/3)*q[j+1]

print("m    d        full distance     least normalized witness norm    normal residual")
for m in range(1, 12):
    d = 3**m
    lo, hi, loff, hoff = [], [], [], []
    for j in range(m):
        s = 3**j
        r = np.arange(d-s)
        digitword = r//s
        w = np.zeros(d-s)
        active = np.ones(d-s, dtype=bool)
        for ell in range(j, m):
            digit = digitword % 3
            mask = active & (digit != 2)
            w[mask] = (1-2*digit[mask])*2.**(s-3**ell)
            active &= digit == 2
            digitword //= 3
        assert not active.any()
        lo.append(coef(j)*w)
        loff.append(-s)
        wrap = coef(j)*2.**(s-d)
        if wrap:
            hi.append(np.full(s, wrap))
            hoff.append(d-s)
    L = sparse.diags(lo, loff, shape=(d,d), format="csr")
    B = sparse.diags(hi, hoff, shape=(d,d), format="csr") if hi else sparse.csr_matrix((d,d))
    C = B + (q[m]/g[m])*sparse.eye(d,format="csr")
    v = h[m]-q[m]**2/g[m]
    assert v > 0
    LT, CT = L.T.tocsr(), C.T.tocsr()
    normal = lambda x: LT@(L@x) + g[m]*(CT@(C@x)) + v*x
    G = LinearOperator((d,d), matvec=normal, dtype=float)
    one = np.ones(d)
    rhs = LT@one
    x, info = cg(G,rhs,rtol=1e-11,atol=0.,maxiter=2500)
    assert info == 0
    sq = lambda x: np.dot(x,x)/d
    value = sq(one-L@x)+g[m]*sq(C@x)+v*sq(x)
    graderr = sq(rhs-normal(x))
    # In exact arithmetic the minimum lies in [value-graderr/v, value].
    print(f"{m:2d} {d:7d}    {np.sqrt(value):.10f}        {1/np.sqrt(value):.10f}"
          f"                {np.sqrt(graderr):.2e}", flush=True)
```
