```python
import numpy as np
from scipy.optimize import minimize

# Mean constraint eliminates u[1]. The epigraph variable bounds all
# normalized residuals, including degree zero.
def residual(v):
    a, b = v[0]+1j*v[1], v[2]+1j*v[3]
    u = np.array([a, 1.5-a-b, b])
    w = 1-u.conj()
    return np.array([.5-np.vdot(u,u).real/3,
                     abs(w[1]*u[0]-w[2]*u[1])/3,
                     abs(w[2]*u[0])/3,
                     abs(w[0]*u[1]-w[1]*u[2])/36,
                     abs(w[0]*u[2])/36])

def con(v):
    r = residual(v)
    return np.r_[r[0], v[4]-r]

rng = np.random.default_rng(42)
best = None
for i in range(32):
    v = np.r_[np.array([0.,0.,1.,0.])+rng.normal(0,.15,4), .09]
    ans = minimize(lambda v:v[4], v, constraints=[dict(type='ineq',fun=con)],
                   method='SLSQP', options=dict(ftol=1e-12,maxiter=300))
    if min(con(ans.x)) >= -1e-9 and (best is None or ans.fun < best.fun):
        best = ans
print("d=3 candidate:",best.x,"residuals:",residual(best.x))
```
