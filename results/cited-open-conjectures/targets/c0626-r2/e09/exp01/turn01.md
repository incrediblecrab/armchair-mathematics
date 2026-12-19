```python
from itertools import product
from math import factorial, prod
import tempfile
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

# Ordinary enumerator first. Its forbidden rows apply when every site has
# capacity at least 3; they are not automatically valid for smaller capacities.
def comps(n, k=5):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in comps(n - i, k - 1):
                yield (i,) + tail

def image(c, a, b):
    d = [0]*5
    for i, v in enumerate(c):
        d[(a*i+b) % 5] = v
    return tuple(d)

def degree(c):
    return sum(i*v for i, v in enumerate(c))

n = 17
levels = [list(comps(h)) for h in range(n+1)]
ids = [{c:i for i,c in enumerate(level)} for level in levels]
steps = []
for h in range(n):
    steps.append([np.array([ids[h+1][c[:a]+(c[a]+1,)+c[a+1:]]
                            for c in levels[h]], dtype=np.intp) for a in range(5)])

P, bad = [], []
for c in levels[n]:
    if degree(c) % 5:
        continue
    orbit = {image(c,a,0) for a in range(1,5)}
    if c == min(orbit):
        P.append(c)
        bad.append(any(t[4] == 0 and degree(t) in (5,30) for t in orbit))
D = [c for c in levels[n] if c == min(image(c,a,b) for a in range(1,5) for b in range(5))]
bad = np.array(bad)
const = next(j for j,c in enumerate(D) if max(c) == n)
sel = [ids[n][c] for c in P]
mult = np.array([factorial(n)//prod(factorial(i) for i in c) for c in P], dtype=np.int64)
M = np.empty((len(P),len(D)), dtype=np.int64)
for j,d in enumerate(D):
    T = np.array([[1,0,0,0,0]], dtype=np.int64)
    h = 0
    for v, count in enumerate(d):
        for _ in range(count):
            U = np.zeros((len(levels[h+1]),5), dtype=np.int64)
            for a in range(5):
                U[steps[h][a]] += np.roll(T, (a*v)%5, axis=1)
            T = U
            h += 1
    assert np.array_equal(T[sel].sum(axis=1), mult)
    M[:,j] = 5*T[sel,0] - mult
assert np.array_equal(M[:,const], 4*mult)
# M/(4*mult) is the scalar-averaged character sum, normalized per primal
# word of the given composition. p is the dual probability per affine orbit.
R = M/(4*mult[:,None])
obj = np.zeros(len(D))
obj[const] = -1
res = linprog(obj, A_ub=-R[~bad], b_ub=np.zeros((~bad).sum()),
              A_eq=np.vstack((np.ones(len(D)), R[bad])),
              b_eq=np.r_[1., np.zeros(bad.sum())], bounds=(0,None), method="highs-ds",
              options={"dual_feasibility_tolerance":1e-9, "primal_feasibility_tolerance":1e-9})
out = Path(tempfile.mkdtemp(prefix="egz17-"))
data = dict(M=M, mult=mult, P=np.array(P), D=np.array(D), bad=bad, const=const)
print("rows, forbidden rows, dual orbits:",len(P),bad.sum(),len(D))
print("LP status:",res.message," required constant-orbit mass: 1/78125")
if res.success:
    print("maximum mass (numerical):", -res.fun,"positive orbit masses:",sum(res.x>1e-11))
    data["x"] = res.x
    # Rational upper certificate: on every feasible distribution p,
    # p_const <= max_j (delta_const,j + sum_i v_i M_ij/Q).
    # All v_i on non-forbidden rows must be nonnegative.
    t = np.empty(len(P))
    t[~bad] = -res.ineqlin.marginals
    t[bad] = res.eqlin.marginals[1:]
    Q = 10**32
    v = [round(Q*float(ti)/(4*int(mi))) for ti,mi in zip(t,mult)]
    assert all(v[i]>=0 for i in np.flatnonzero(~bad))
    upper = [int(j==const)*Q + sum(v[i]*int(M[i,j]) for i in range(len(P)) if v[i])
             for j in range(len(D))]
    U = max(upper)
    print("exact upper numerator / denominator:",U,Q)
    print("exactly excludes required mass:",78125*U < Q)
    if 78125*U < Q:
        print("certificate nonzero (primal composition, multiplier):",
              [(P[i],w) for i,w in enumerate(v) if w])
np.savez_compressed(out/"ordinary.npz",**data)
print("cache:",out/"ordinary.npz")
```
