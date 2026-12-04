```python
import numpy as np
from math import factorial
from sympy import bernoulli

# Fit a zero-free polynomial Q to the actual F. This turn is exploratory:
# passing on the circular grid is not yet a bound between grid points.
L, m, N = 96, 12, 65536
z = np.exp(2j*np.pi*np.arange(N)/N)
def filled(w):
    s = 1/(1-w)
    V = np.exp(-s*np.log(L))
    H = (1-w)*L*V + w*V/2
    for n in range(1,L):
        H += w*np.exp(-s*np.log(n))
    A = V*s/L
    for k in range(1,m+1):
        H += w*float(bernoulli(2*k)/factorial(2*k))*A
        A *= ((s+2*k-1)/L)*((s+2*k)/L)
    return H

# Use the germ at a fixed radius, not independently chosen log branches on
# the tested circles. If f_0=1 then n f_n = sum_{j=1}^n j l_j f_{n-j}.
r0 = 0.97
K = 256
f = (np.fft.fft(filled(r0*z))[:K+1]/N).real / r0**np.arange(K+1)
ell = np.zeros(K+1)
for n in range(1,K+1):
    ell[n] = f[n] - np.dot(np.arange(1,n)*ell[1:n], f[n-1:0:-1])/n

# Q=(1+p/64)^64, p(0)=0. Round p to rational coefficients and impose
# ||p||_{l^1}<64, guaranteeing that Q is zero-free even on the unit circle.
den = 10000
radii = [0.99,0.995,0.999,0.9995,0.9999]
W = [r*z for r in radii]
F = [filled(w) for w in W]
print("radii:",radii)
print("max |F-1|:",[round(float(max(abs(h-1))),7) for h in F])
best = np.full(len(W),np.inf)
winner = [None]*len(W)
for d in [1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,256]:
    for taper in [False,True]:
        t = 1-np.arange(d+1)/(d+1) if taper else np.ones(d+1)
        nums = np.rint(-den*t*ell[:d+1]).astype(np.int64)
        assert sum(abs(int(i)) for i in nums)<64*den
        err = []
        for i,(w,h) in enumerate(zip(W,F)):
            p = np.polynomial.polynomial.polyval(w,nums/den)
            g = h*(1+p/64)**64
            e = float(np.max(abs(g-1)))
            err.append(e)
            if e < best[i]:
                best[i] = e
                winner[i] = (d,taper)
        if max(err)<1 and d<=16:
            print("small passing candidate:",d,taper,nums.tolist(),
                  [round(e,7) for e in err])
print("best sampled errors:",best.tolist())
print("winning (degree,taper):",winner)
```
