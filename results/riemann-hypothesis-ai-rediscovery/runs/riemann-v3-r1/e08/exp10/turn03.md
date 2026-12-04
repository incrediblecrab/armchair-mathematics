```python
import numpy as np
from math import factorial
from scipy.optimize import root
from scipy.special import bernoulli

# New rectangle: no zero count or moment sign from the calibration is assumed.
corners = [-.5+29j, 1.5+29j, 1.5+34j, -.5+34j]
edges = list(zip(corners,corners[1:]+corners[:1]))
T = 31.5
N,M = 20,8
B = bernoulli(2*M)
coeff = [B[2*j]/factorial(2*j) for j in range(1,M+1)]
def H(s,a):
    s,a = np.broadcast_arrays(np.asarray(s,complex),np.asarray(a,float))
    X = N+a
    h = coeff[-1]
    for j in range(M-1,0,-1):
        h = coeff[j-1] + h*(s+2*j-1)*(s+2*j)/(X*X)
    return (sum(np.exp(-s*np.log(k+a)) for k in range(N))
            + np.exp(-s*np.log(X))*(X/(s-1)+.5+s*h/X))

A,L = np.linspace(.5,1,65),np.linspace(0,1,129)
for name,(p,q) in zip(("bottom","right","top","left"),edges):
    point = lambda t: p+(q-p)*t
    V = H(point(L)[:,None],A[None,:])
    dl,da = np.angle(V[1:,:]/V[:-1,:]),np.angle(V[:,1:]/V[:,:-1])
    deg = np.rint((dl[:,:-1]+da[1:,:]-dl[:,1:]-da[:-1,:])/(2*np.pi)).astype(int)
    print(name,"sampled net degree",deg.sum())
    for i,j in np.argwhere(deg!=0):
        def eq(v):
            y = H(point(v[0]),v[1])
            return [y.real,y.imag]
        sol = root(eq,[(L[i]+L[i+1])/2,(A[j]+A[j+1])/2],tol=1e-11)
        print("  degree",deg[i,j],"a",sol.x[1],"s",point(sol.x[0]))

# Exploratory contour moments, centered to avoid cancellation in 2p2-p1^2.
Z = np.concatenate([np.linspace(p,q,513)[:-1] for p,q in edges])
W = -1j*(Z-.5)-T
for a in np.linspace(.5,1,9):
    V = H(Z,a)
    increments = np.log(np.roll(V,-1)/V)/(2j*np.pi)
    m = [np.sum((W**k+np.roll(W,-1)**k)*increments/2) for k in range(3)]
    print("a",a,"N",round(m[0].real),"centered moments",m[1],m[2],
          "D",2*m[2]-m[1]**2 if round(m[0].real)==2 else None)
```
