```python
import numpy as np
import sympy as sp
from fractions import Fraction

z = sp.symbols("z")
entries = 0

def theta_exponents(profile):
    _, b, c = profile
    l1, l2 = b + c, c
    return l1 - l2 + 1, l1 + l2 + 2

for t in range(25):
    h = t + 2
    states = [(a, c) for a in range(t + 1) for c in range(t + 1 - a)]
    a, c = np.array(states, dtype=np.int64).T
    full, end = states.index((0, 0)), states.index((t, 0))
    n = len(states)

    # Count intervening odd frequencies w directly, testing all four paths.
    T = np.zeros((n, n), dtype=np.int64)
    for w in range(t + 1):
        T += (((a + c)[:, None] + w <= t)
              & (a[:, None] + c[None, :] + w <= t)
              & (c[:, None] + a[None, :] + w <= t)
              & ((a + c)[None, :] + w <= t))
    i = np.arange(t + 1)
    H = ((a[:, None] <= i) & (i <= t - c[:, None])).astype(np.int64)
    assert np.array_equal(T, H @ H.T)
    assert np.all(T[:, full] > 0) and np.all(T[full, :] > 0)
    entries += T.size

    # This integer identity identifies the Perron mode via the Dirichlet Laplacian.
    I = np.eye(t + 1, dtype=np.int64)
    L = 2*I - np.eye(t + 1, k=1, dtype=np.int64) - np.eye(t + 1, k=-1, dtype=np.int64)
    assert np.array_equal((H.T @ H) @ L, h*I)

    # At z=exp(pi*i/(2h)), S(r)=2i*sin(r*pi/(2h)).
    P = sp.Poly(sp.cyclotomic_poly(4*h, z), z)
    def S(r):
        return sp.Poly(z**r + z**(2*h-r), z)

    u = [S(2*(j+1)) for j in i.tolist()]
    def amplitude(row):
        return sum((u[j] for j in np.flatnonzero(H[row])), sp.Poly(0, z))

    # d=2-2*cos(pi/h); check each independently computed ratio equals 2/d.
    d = sp.Poly(2 - z**2 + z**(2*h-2), z)
    assert (d*amplitude(full) - 2*amplitude(end)).rem(P).is_zero
    r, s = theta_exponents((0, t, 0))
    v, w = theta_exponents((t, 0, 0))
    assert (d*S(r)*S(s) - 2*S(v)*S(w)).rem(P).is_zero

    if t in (2, 4, 12, 24):
        # Exact bounds over every possible nonnegative nonzero tail after 8 steps.
        top, bottom = T[full].astype(object), T[end].astype(object)
        for _ in range(7):
            top, bottom = top @ T, bottom @ T
        ratios = [Fraction(int(x), int(y)) for x, y in zip(top, bottom)]
        print(f"t={t}: T^8 column-ratio bounds [{min(ratios)}, {max(ratios)}]")

print(f"t=0..24: {entries} direct transition counts checked; "
      "both boundary-ratio residuals zero in every cyclotomic field.")
print("Exact common ratios at t=0..4:",
      [sp.radsimp(1/(1-sp.cos(sp.pi/(t+2)))) for t in range(5)])
```
