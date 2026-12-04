```python
import numpy as np
from scipy.linalg import eigvals, companion
import mpmath as mp
mp.mp.dps = 120

# Seed e_0 = 1. Columns are W^j 1 / b_j. For j <= d, at most
# one factor is the boundary weight w(d*q-1); it has mean zero.
def krylov_columns(d, n):
    def w(k):
        j = 0
        while k % 3 == 2:
            k //= 3
            j += 1
        return (-1 if k % 3 else 1) * mp.power(2, -3**j)
    weights = [w(i) for i in range(d-1)]
    var = mp.mpf(0)
    for h in range(10):
        var += mp.mpf(2)/3**(h+1) * mp.power(2, -2*d*3**h)
    sigma = mp.sqrt(var)
    b = [mp.mpf(1)]
    for j in range(n):
        b.append(b[-1]*w(j))
    C = mp.matrix(2*d, n+1)
    for r in range(d):
        g, crossed = mp.mpf(1), False
        for j in range(n+1):
            C[r + d*int(crossed), j] = g/b[j]/mp.sqrt(d)
            k = (r-j-1) % d
            if k == d-1:
                g *= sigma
                crossed = True
            else:
                g *= weights[k]
    return C,b

for n in [3,9,27]:
    C,b = krylov_columns(n,n)
    V, u = C[:,:n], C[:,n]
    a = mp.lu_solve(V.T*V,V.T*u)
    # chi(z)=z^n - sum_j a_j*b_n/b_j*z^j.
    coef = [a[j]*b[n]/b[j] for j in range(n)]
    scale = max(abs(coef[j])**(mp.mpf(1)/(n-j)) for j in range(n))
    roots = eigvals(companion([1.] + [-float(coef[j]/scale**(n-j))
                                      for j in reversed(range(n))])) * float(scale)
    print("n",n,"normalized Krylov column condition", np.linalg.cond(np.array(V.tolist(),float)))
    print("Ritz values", sorted([complex(round(z.real,10),round(z.imag,10)) for z in roots],
                                key=lambda z:(z.real,z.imag)))
    print("log10 |chi(0)|", mp.nstr(mp.log10(abs(coef[0])),12))
```
