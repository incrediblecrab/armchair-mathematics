```python
import numpy as np
rng = np.random.default_rng(63201)
# Barycentric coordinates on Q. Positive t runs from the equator to each pole.
# W={b_i>=l_i} is an oblique footprint. K_t intersect W is again a
# translated homothet; if empty, charge one strip for the entire slice.
t = (np.arange(48)+0.5)/48
best = (np.inf, None)
for batch in range(160):
    n = 768
    lam = rng.beta(.72,.72,n)
    O = rng.dirichlet([.65]*3,n)
    d = rng.normal(size=(n,3))
    d -= d.mean(axis=1,keepdims=True)
    d *= (10**rng.uniform(-1,1.3,n))[:,None]
    p = O+lam[:,None]*d
    q = O-(1-lam[:,None])*d
    F = 1+np.maximum(-p,0).sum(1)+np.maximum(-q,0).sum(1)
    r = rng.uniform(.22,.85,n)
    l = (1-r[:,None])*rng.dirichlet([.6]*3,n)
    shift = rng.normal(size=(n,3))
    shift -= shift.mean(axis=1,keepdims=True)
    l += shift*rng.choice([0,.05,.22],n)[:,None]
    def cuts(p):
        a = np.maximum(0,l[:,None,:]-p[:,None,:]*t[None,:,None]).sum(2)
        return np.minimum(1-t,a).mean(axis=1)
    S = 2*(lam*cuts(p)+(1-lam)*cuts(q))
    ratio = S+r*r/F
    ratio[F<1.00001] = np.inf
    i = ratio.argmin()
    if ratio[i]<best[0]:
        best = ratio[i], (lam[i],O[i],d[i],l[i],S[i],r[i]**2/F[i],F[i])
print("Lowest sampled sum of shadow fractions, NOT physical cost:",best)
```
