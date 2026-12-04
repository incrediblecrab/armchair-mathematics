```python
import math
import mpmath as mp
import numpy as np
from numpy.polynomial import chebyshev as ch
from scipy.fft import dct
from scipy.special import bernoulli, loggamma

# Finite-block experiment, not interval arithmetic or an asymptotic estimate.
mp.mp.dps = 25
K = 12
B = bernoulli(2 * K)
em = [float(B[2*k]) / math.factorial(2*k) for k in range(1, K+1)]

def hardy(t):
    t = np.asarray(t, dtype=float)
    N = math.ceil(t.max()) + 4
    n = np.arange(1, N, dtype=float)
    ln, wt = np.log(n), 1 / np.sqrt(n)
    out = np.empty(t.size, dtype=complex)
    for start in range(0, t.size, 64):
        v = t.ravel()[start:start+64]
        s = 0.5 + 1j*v
        z = (np.exp(-1j*v[:, None]*ln) * wt).sum(axis=1)
        tail = N / (s-1) + 0.5
        term = s / N
        for k, c in enumerate(em, 1):
            tail += c * term
            term *= ((s + 2*k-1)/N) * ((s + 2*k)/N)
        z += np.exp(-s * math.log(N)) * tail
        theta = loggamma(0.25 + 0.5j*v).imag - 0.5*v*math.log(math.pi)
        out[start:start+len(v)] = np.exp(1j*theta) * z
    return out.reshape(t.shape)

def coefficients(values):
    c = dct(values, type=1, axis=-1) / (values.shape[-1]-1)
    c[..., [0, -1]] *= 0.5
    return c

def fit(centers, width, degree):
    # Fit on an enlarged interval. The actual cell is |y| <= 1/2,
    # where t = center + width*y and normalized x = y + 1/2.
    nodes = np.cos(np.pi * np.arange(degree+1) / degree)
    values = hardy(centers[:, None] + width*nodes)
    p = coefficients(values.real)
    d3 = ch.chebder(p, m=3, axis=1)
    # Re-expand d^3 p/dx^3 in u=2y, on [-1,1]. Its coefficient
    # l1 norm bounds the polynomial's supremum throughout the cell.
    c3 = coefficients(ch.chebval(nodes/2, d3.T))
    return p, c3, np.max(np.abs(values.imag))

def masses(polys, amplitudes):
    mass = []
    for p, A in zip(polys, amplitudes):
        cuts = [-0.5, 0.5]
        for level in (-A/64, A/64):
            q = p.copy()
            q[0] -= level
            roots = ch.chebroots(q)
            cuts.extend(z.real for z in roots
                        if abs(z.imag) < 1e-8 and -0.5 < z.real < 0.5)
        cuts = np.sort(cuts)
        mid = (cuts[:-1] + cuts[1:]) / 2
        mass.append(np.diff(cuts)[np.abs(ch.chebval(mid, p)) <= A/64].sum())
    return np.asarray(mass)

M = 64
print("M=64; width = k*pi/log(H/(2*pi)); normalized f = Z/A")
print("H k    J   mean_mass    score    score(2A)  max_mass_diff  max_d3_ref_err  max_imag")
for H in (128, 1024, 4096):
    for k in (1, 2, 3):
        width = k * math.pi / math.log(H / (2*math.pi))
        edges = H + width*np.arange(M+1)
        centers = (edges[:-1] + edges[1:]) / 2
        ze = hardy(edges).real
        J = int(np.sum(ze[:-1]*ze[1:] < 0))
        pc, cc, ic = fit(centers, width, 16)
        pf, cf, iff = fit(centers, width, 24)
        discrepancy = np.abs(cf - np.pad(cc, ((0,0), (0,8)))).sum(axis=1)

        # One amplitude per cell for BOTH the derivative and small-value tests.
        # The cushion for the true-function interpolation error is empirical.
        A = (1.01 * (np.abs(cf).sum(axis=1) + discrepancy) + 1e-6) / 6
        m = masses(pf, A)
        mc = masses(pc, A)
        m2 = masses(pf, 2*A)
        err = 0.0
        for i, u in ((0,-1.0), (M//2,0.25), (M-1,1.0)):
            t = mp.mpf(float(centers[i])) + mp.mpf(width)*u/2
            actual = float(mp.mpf(width)**3 * mp.siegelz(t, derivative=3))
            err = max(err, abs(actual - ch.chebval(u, cf[i])))
        print(f"{H:4} {k}  {J:3}   {m.mean():.7f}  {J/M-4*m.mean(): .7f}  "
              f"{J/M-4*m2.mean(): .7f}    {np.max(abs(m-mc)):.2e}        "
              f"{err:.2e}        {max(ic,iff):.2e}", flush=True)
```
