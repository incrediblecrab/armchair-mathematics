```python
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

path = Path("/tmp/egz17-gn6_3u90/ordinary.npz")
z = np.load(path)
P, D, M, mult, j0 = z["P"], z["D"], z["M"], z["mult"], int(z["const"])
def orbit(c):
    return {tuple(int(c[(i*a)%5]) for i in range(5)) for a in range(1,5)}
orbs = [orbit(c) for c in P]
sz = np.array([len(o) for o in orbs])
R = M/(4*mult[:,None])
i0 = next(i for i,c in enumerate(P) if c[0]==17)
cost = -(np.arange(len(D))==j0).astype(float)
Q = 10**17
for m in range(8):
    # This strengthened ordinary mask is sufficient, not necessary, for a
    # split enumerator: it protects every permutation of the m full sites.
    bad = np.array([any(c[4]<=m and sum(i*v for i,v in enumerate(c)) in (5,30)
                        for c in o) for o in orbs])
    if not m:
        assert np.array_equal(bad,z["bad"])
    res = linprog(cost, A_ub=-R[~bad], b_ub=np.zeros((~bad).sum()),
                  A_eq=np.vstack((np.ones(len(D)),R[bad])),
                  b_eq=np.r_[1.,np.zeros(bad.sum())],bounds=(0,None),method="highs-ds",
                  options={"dual_feasibility_tolerance":1e-9,"primal_feasibility_tolerance":1e-9})
    print("m, forbidden, status:",m,bad.sum(),res.status,flush=True)
    if not res.success: break
    print("numerical max code size:",-res.fun*5**16)
    if -res.fun*5**16 <= 5**9:
        print("Strengthening no longer gives a feasible-size construction; need the actual split.")
        break
    f = R@res.x
    u = [0 if bad[i] or i==i0 else max(0,round(Q*float(f[i]))) for i in range(len(P))]
    T = sum(int(mult[i])*int(sz[i])*v for i,v in enumerate(u))
    # Exact per-word coefficients: f(0)=1, f(w)=(5^9-1)*u[i]/T otherwise.
    # Fourier positivity on the whole group is tested after multiplying by 4T.
    margin = min(4*T+(5**9-1)*sum(int(sz[i])*int(M[i,j])*v for i,v in enumerate(u) if v)
                 for j in range(len(D)))
    print("exact T, least Fourier numerator, positive nonconstant rows:",
          T,margin,sum(v>0 for v in u),flush=True)
    if margin>=0:
        np.savez_compressed(path.parent/f"ordinary_feasible_{m}.npz",u=np.array(u),m=m)
```

