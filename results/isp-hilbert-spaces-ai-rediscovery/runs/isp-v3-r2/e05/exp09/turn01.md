```python
import itertools
import numpy as np
from scipy.linalg import svd, svdvals

D = np.array([[1., -1.], [1., -1.]])
R = np.array([[0., 1.], [0., 0.]])

def section(n):
    C = np.eye(1)
    for j in range(n.bit_length() - 1, 0, -1):
        C = np.kron(np.eye(len(C)), D) + 4.**(-(1 << j)) * np.kron(C, R)
    return C

def measurements(X, A):
    n = len(X)
    U, s, Vh = svd(X)
    V = Vh.conj().T
    t = 1 / np.hypot(1, s)
    h = s * t
    # Frames for graph(X) and its orthogonal complement.
    G = np.vstack((U*h, V*t))
    F = np.vstack((U*t, -V*h))
    leak = svdvals(F.conj().T @ np.vstack((0.25*A @ G[n:], G[:n])))[0]
    comp = np.sum(abs(U[0]*t)**2)
    w = np.sqrt(1 + np.arange(n))  # W_jj = j+1, fixed across sections
    _, sy, Vyh = svd(w[:,None]*X/w[None,:])
    pin = np.sum((abs(Vyh[:,0])/np.hypot(1,sy))**2) / w[0]**2
    # Independently evaluate the normalized square defect in singular coordinates.
    normdef = svdvals(t[:,None]*(U.conj().T @ (0.25*A-X@X) @ V)*t)[0]
    return leak, pin, comp, abs(leak-normdef)

for n in (1, 2, 4):
    m = 2*n
    A, B = section(n), section(m)
    powers = [np.eye(m)]
    for j in range(1, m):
        powers.append(powers[-1] @ (m*m*B))
    powers = np.stack(powers)[:,:n,:n]
    phases = np.exp(1j*np.pi*np.arange(m)/m)
    rows = []
    for tail in itertools.product((1,-1), repeat=m-1):
        signs = (1,) + tail  # global sign preserves all three measurements
        alpha = np.fft.fft(phases*np.array(signs))/m
        X = np.einsum("i,ijk->jk", alpha/(2*m), powers)
        leak, pin, comp, err = measurements(X, A)
        rows.append((leak, pin, comp, ''.join('+' if s==1 else '-' for s in signs), err))
    print("N =", n, "max leakage formula discrepancy =", max(r[4] for r in rows))
    for floor in (0, 0.01, 0.05, 0.1, 0.2):
        eligible = [r for r in rows if min(r[1], r[2]) >= floor]
        print("pin floor", floor, "count", len(eligible),
              "best (leak, weighted pin, complementary pin, signs)",
              min(eligible)[:4] if eligible else None)
```
