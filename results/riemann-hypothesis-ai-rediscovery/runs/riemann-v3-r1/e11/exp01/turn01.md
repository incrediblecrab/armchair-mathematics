```python
import numpy as np
from math import pi, exp, factorial
from scipy.special import roots_laguerre, zeta, gamma

# For z=w², F(z)=Xi(1/2+16w), Xi(s)=s(s-1)Lambda(s).
# Set y=pi*n²*exp(2t) in the twice-integrated-by-parts theta formula.
x, weight = roots_laguerre(128)
N = 30
a = np.zeros(N+1)
for n in range(1,6):
    p = pi*n*n
    y = p+x
    W = 2*exp(-p)*weight*(y/p)**0.25*(4*y-6)
    u = 8*np.log1p(x/p)
    for k in range(N+1):
        a[k] += W @ (u**(2*k)/float(factorial(2*k)))

def graeffe(v):
    even, odd = v[::2], v[1::2]
    r = np.zeros(len(v))
    p = np.convolve(even, even)
    q = np.convolve(odd, odd)
    r[:len(p)] += p
    r[1:1+len(q)] -= q
    return r

print("exploratory coefficients", a[:9])
print("sum vs Xi(16.5)", sum(a), 16.5*15.5*pi**(-8.25)*gamma(8.25)*zeta(16.5))
M = 32*31*pi**(-16)*gamma(16)*zeta(32)
print("Xi(32)", M, "tail estimate", M*(32/63)**(2*N+2))
v = a.copy()
for j in range(7):
    other = abs(v[0])+sum(abs(v[2:]))
    print("round",j,"linear",v[1],"others",other,
          "normalized margin",(abs(v[1])-other)/sum(abs(v)))
    v = graeffe(v)
```
