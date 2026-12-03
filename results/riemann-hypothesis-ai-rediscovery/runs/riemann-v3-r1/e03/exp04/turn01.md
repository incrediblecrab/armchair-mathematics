```python
import numpy as np
from scipy.signal import correlate
from scipy.linalg import solve_toeplitz
import mpmath as mp

T = 14
s = 1 + 1j*T
# F_d(x) = floor(d/x) mod 2. Normalizing by sqrt(d) gives a Toeplitz Gram matrix.
moment = complex(mp.altzeta(s)/s)
print("Mellin moment of F_1:", moment)
dt = 2**-15
t = (np.arange(int(32/dt)) + 0.5)*dt
g = np.exp(-t/2)*(np.floor(np.exp(t)).astype(np.int64) % 2)
ac = correlate(g,g,mode="full",method="fft")[len(g)-1:]*dt
print("autocorrelation at zero:", ac[0], "exact:", np.log(2))
for h in [1/8,1/16,1/32,1/64]:
    for L in [2,4,8,16,24]:
        n = round(L/h)+1
        u = h*np.arange(n)
        col = ac[np.arange(n)*round(h/dt)]
        b = np.conj(moment)*np.exp((-0.5+1j*T)*u)
        c = solve_toeplitz(col,b)
        err = 1-np.vdot(b,c).real
        print(f"h={h:g} L={L:2}  predicted error={err:.8f}  "
              f"sum|normalized coeff|={np.sum(abs(c)):.3g}  "
              f"sum|raw coeff|={np.sum(abs(c)*np.exp(u/2)):.3g}")
```
