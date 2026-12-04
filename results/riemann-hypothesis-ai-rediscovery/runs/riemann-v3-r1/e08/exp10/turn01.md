```python
import numpy as np
from math import factorial
from scipy.optimize import root
from scipy.special import bernoulli

# Exploratory only: locate crossings before constructing interval certificates.
B = bernoulli(20)
def H(s, a):
    s, a = np.broadcast_arrays(np.asarray(s, complex), np.asarray(a, float))
    x = 24 + a
    v = sum(np.exp(-s * np.log(k + a)) for k in range(24))
    v += np.exp((1 - s) * np.log(x)) / (s - 1) + .5 * np.exp(-s * np.log(x))
    rising = s.copy()
    for j in range(1, 11):
        v += B[2*j] / factorial(2*j) * rising * np.exp((-s-2*j+1) * np.log(x))
        rising = rising * (s+2*j-1) * (s+2*j)
    return v

corners = [-.5+12j, 1.5+12j, 1.5+27j, -.5+27j]
edges = list(zip(corners, corners[1:]+corners[:1]))
L = np.linspace(0, 1, 129)
A = np.linspace(.5, 1, 65)
endpoint_angles = np.zeros(2)
for name, (z0, z1) in zip(("bottom","right","top","left"), edges):
    def point(l):
        return z0 + (z1-z0)*l
    V = H(point(L)[:,None], A[None,:])
    dl = np.angle(V[1:,:]/V[:-1,:])
    da = np.angle(V[:,1:]/V[:,:-1])
    deg = np.rint((dl[:,:-1] + da[1:,:] - dl[:,1:] - da[:-1,:]) / (2*np.pi)).astype(int)
    endpoint_angles += dl[:,[0,-1]].sum(axis=0)
    print(name, "sampled face degree", deg.sum(), "min endpoint moduli",
          np.min(abs(V[:,[0,-1]]),axis=0))
    for i,j in np.argwhere(deg != 0):
        def eq(v):
            y = H(point(v[0]), v[1])
            return [y.real, y.imag]
        sol = root(eq, [(L[i]+L[i+1])/2,(A[j]+A[j+1])/2],tol=1e-12)
        l,a = sol.x
        print("  degree", deg[i,j], "a", format(a,'.12f'), "s", point(l),
              "residual", max(map(abs,eq(sol.x))))
print("sampled endpoint windings [a=1/2,a=1]", endpoint_angles/(2*np.pi))
```
