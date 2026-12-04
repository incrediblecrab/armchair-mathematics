```python
import numpy as np
from scipy.linalg import schur
from scipy.special import eval_legendre

# Shifted orthonormal Legendre coordinates on [0,1], u = e_0.
def compression(N):
    j = np.arange(1, N)
    d = 1 / (2 * np.sqrt((2*j - 1) * (2*j + 1)))
    C = np.diag(d, -1) - np.diag(d, 1)
    C[0, 0] = 0.5
    return C

def late_indicator(N, mass):
    # First N coefficients of 1_[1-mass,1]; its full squared norm is mass.
    j = np.arange(1, N)
    s = 1 - 2*mass
    return np.r_[mass, (eval_legendre(j-1, s) - eval_legendre(j+1, s))
                 / (2*np.sqrt(2*j+1))]

print("Numerical diagnostics; not certificates for ill-conditioned spectral splits.")
print("split N rank anchorX anchorY  m g  xTail   yBand(j=2,4,8)  fullXerr  invResidual")
for N in (8, 12, 16, 20, 24, 28, 32):
    C = compression(N)
    eig = np.linalg.eigvals(C)
    cut = np.median(eig.real)
    for name, select in (("upper", lambda z: z.imag > 0),
                         ("lowRe", lambda z: z.real < cut)):
        R, U, d = schur(C.astype(complex), output='complex', sort=select)
        if not 0 < d < N:
            continue
        u = np.eye(N)[0]
        W = U[:, :d]
        s = W @ W[0, :].conj()
        t = u - s
        ax, ay = np.linalg.norm(s), np.linalg.norm(t)
        x, y = s/ax, t/ay
        m, g = N//2, max(1, int(np.sqrt(N)))
        r = m+g
        alpha = ax**2
        target = late_indicator(N, alpha)
        fullerr = np.sqrt(max(0, 2*alpha - 2*np.vdot(target, s).real)) / ax
        inv = np.linalg.norm(C@W - W@R[:d,:d], 2)
        band = " ".join(f"{np.linalg.norm(y[min(j,r):r]):.4f}" for j in (2,4,8))
        print(f"{name:5s} {N:2d} {d:2d} {ax:.5f} {ay:.5f}  {m:2d} {g} "
              f"{np.linalg.norm(x[m:]):.4f}  {band}  {fullerr:.4f}  {inv:.1e}")
```
