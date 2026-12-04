```python
import numpy as np
from scipy.special import bernoulli, factorial
from math import pi, log
from fractions import Fraction

N, m = 48, 8
B = bernoulli(2*m)[2::2] / factorial(np.arange(2, 2*m+1, 2))
def H(s,a):
    x = N+a
    L = np.log(np.arange(N)+a)
    p = np.exp(-s*L)
    v, d = sum(p), -sum(p*L)
    f = x**(1-s)/(s-1)
    v += f
    d += f*(-log(x)-1/(s-1))
    f = 0.5*x**(-s)
    v += f
    d -= f*log(x)
    u, du = 1+0j, 0j
    for j in range(2*m-1):
        u, du = u*(s+j), du*(s+j)+u
        if j%2==0:
            f = B[j//2]*x**(-s-j-1)
            v += f*u
            d += f*(du-u*log(x))
    return v,d

for k in (1,2):
    s = 2j*pi*k/log(2)
    minslope, maxspeed = float('inf'), 0
    for j in range(65):
        a = 0.5+j/128
        if j: s += speed/128
        for _ in range(4):
            v,d = H(s,a)
            s -= v/d
        v,d = H(s,a)
        speed = s*H(s+1,a)[0]/d
        minslope, maxspeed = min(minslope,abs(d)), max(maxspeed,abs(speed))
        if j%8==0: print(k, Fraction(64+j,128), s, "residual",abs(v))
    print("sampled min |H_s|, max |ds/da|:",minslope,maxspeed)
```
