```python
import numpy as np
from scipy.special import roots_legendre
from scipy.optimize import minimize_scalar

# Test a partition-independent obstruction to the proposed perturbations.
# Use the sharp-family ball density on the *enlarged* hull. Each outward
# pyramid has scaled face coordinates (t,Y) and roof
# min((1-t)/(1-a),(t+Y)/(a*(1+f)),(t-Y)/(a*(1-f))).
# On its limiting face the ball density integrates over Y as arcsine;
# after division by b the first variation is dt times the mean roof.
# At fixed t increasing b spreads Y, so concavity makes b=infinity worst.
z,w=roots_legendre(320)
t=(z[:,None]+3)/4
w=w/4
cs=np.cos((np.arange(512)+.5)*np.pi/512)[None,:]
Y=np.sqrt(np.maximum(0,.25-(1-t)**2))*cs

def deriv(a,f):
    Q=np.full_like(Y,np.inf)
    for val,den in [(1-t,1-a),(t+Y,a*(1+f)),(t-Y,a*(1-f))]:
        if den>1e-14: Q=np.minimum(Q,val/den)
    return w@Q.mean(axis=1)

for a in [0,.01,.05,.1,.2,.3,.4,.5,.6,.7,.8,.9,.95,1.]:
    grid=np.linspace(0,1,25)
    ds=np.array([deriv(a,f) for f in grid])
    j=ds.argmin()
    res=minimize_scalar(lambda f:deriv(a,f),bounds=(grid[max(0,j-1)],grid[min(24,j+1)]),
                        method="bounded")
    f=grid[j] if ds[j]<=res.fun else res.x
    print("a",a,"worst f",round(f,6),"mass derivative",round(deriv(a,f),9),
          "excess over target",round(deriv(a,f)-.125,9))
```

