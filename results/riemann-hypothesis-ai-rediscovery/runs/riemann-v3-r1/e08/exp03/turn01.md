```python
from fractions import Fraction as Q
import mpmath as mp
import numpy as np

r = Q(9, 10)
# For the toy residual -2w, the only nonzero autocorrelation is at lag zero.
def toy(k):
    return Q(1) if k == 0 else Q(0) if k == 1 else (2*r)**(k-2)/k
a, b, c = map(toy, [1, 4, 3])
print("toy off-diagonals:", a, b, c)
print("toy principal minors:", [1-x*x for x in (a,b,c)])
print("toy determinant:", 1+2*a*b*c-a*a-b*b-c*c)

# Exploratory only: recover the radial coefficients of F-1 on |w|=0.9.
mp.mp.dps = 35
N = 512
samples = []
for j in range(N//2+1):
    w = mp.mpf("0.9")*mp.exp(2j*mp.pi*j/N)
    samples.append(complex(w*mp.zeta(1/(1-w))-1))
values = np.array(samples + [v.conjugate() for v in samples[-2:0:-1]])
u = (np.fft.fft(values)/N).real
u[0] = 0
u = u[:N//2]
# n*[w^n]log(1+R) = n*R_n - sum_{k=1}^{n-1} k*log_k*R_{n-k}.
logcoef = np.zeros(65)
for n in range(1,len(logcoef)):
    logcoef[n] = u[n] - sum(k*logcoef[k]*u[n-k] for k in range(1,n))/n
def entry(k):
    return np.dot(u[:len(u)-k], u[k:]) + (u[k]-logcoef[k] if k else 0)
M = np.array([[entry(abs(i-j)) for j in (0,1,4)] for i in (0,1,4)])
print("F, Q=1 radial entries at lags 0,1,3,4:", [entry(k) for k in (0,1,3,4)])
print("normalized determinant:", np.linalg.det(M/M[0,0]))
print("sum of first 64 absolute radial coefficients:", sum(abs(u[1:65])))
print("sampled max |R|:", max(abs(values)))
```
