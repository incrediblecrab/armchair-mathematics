```python
from fractions import Fraction as Q
from math import gcd, isqrt
import numpy as np
from sympy import primerange, kronecker_symbol

# Calibrate Waldspurger for d=rf-rg, not for b=d/4:
# d(t)^2 = K_s sqrt(t) L(E tensor chi_{-4t},1), t == s mod 80.
# For s=2m the twist conductor is 2^6 * 5^2 * m^2 = (20s)^2:
# ramified quadratic twist of Steinberg at 2; conductor exponent 2
# at primes dividing m; unramified twist at 5. For these four seeds
# the central value is nonzero (paper, Lemma 6.6), hence root number +1.
M = 11000
U = 1 << 144
def floor(x):
    return x.numerator // x.denominator
def ceil(x):
    return -floor(-x)
def enclose(x, y, scale=U):
    return Q(floor(x*scale), scale), Q(ceil(y*scale), scale)
def show(x, y):
    scale = 10**15
    return (floor(x*scale), ceil(y*scale), scale)

def atan_inv(k):
    s = sum((Q((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(50)), Q(0))
    return s, s+Q(1, 101*k**101)
a,b = atan_inv(5)
c,d = atan_inv(239)
pi0,pi1 = enclose(16*a-4*d, 16*b-4*c)
def exp_partial(x, j):
    term = total = Q(1)
    for k in range(1, j+1):
        term *= -x/k
        total += term
    return total

# Exact Euler coefficients from finite-field point counts on 50b1.
sp = list(range(M+1))
ap = {}
for p in primerange(2, M+1):
    for j in range(p*p, M+1, p):
        if sp[j] == j:
            sp[j] = p
    if p in (2, 5):
        ap[p] = p-sum((y*y+x*y+y-x**3-x*x+3*x-1) % p == 0
                      for x in range(p) for y in range(p))
    else:
        x = np.arange(p, dtype=np.int64)
        leg = np.full(p, -1, dtype=np.int8)
        leg[x*x % p] = 1
        leg[0] = 0
        ap[p] = -int(leg[(((4*x+5)*x-10)*x+5) % p].sum())
aE = [0, 1]+[0]*(M-1)
for n in range(2, M+1):
    p = sp[n]
    m = n//p
    aE[n] = ap[p]*aE[m]-(p*aE[m//p] if m % p == 0 and p not in (2,5) else 0)
assert aE[1:16] == [1,1,-1,1,0,-1,-2,1,-2,0,-3,-1,4,-2,0]

def upmul(x,y):
    return (x*y+U-1)//U
def uppow(x,n):
    r = U
    while n:
        if n & 1:
            r = upmul(r,x)
        x = upmul(x,x)
        n //= 2
    return r

for s, ds in [(2,2),(22,-6),(42,8),(62,-4)]:
    # Split the Mellin integral at the Fricke fixed point:
    # L = 2 sum chi(n) aE(n) q^n/n, q=exp(-pi/(10s)).
    q0 = floor(U*exp_partial(pi1/(10*s), 27))
    q1 = ceil(U*exp_partial(pi0/(10*s), 26))
    assert 0 < q0 <= q1 < U
    chi = [int(kronecker_symbol(-4*s, j)) for j in range(4*s)]
    lo = hi = 0
    for n in range(M, 0, -1):
        z = 2*U*aE[n]*chi[n % (4*s)]
        lo += z//n
        hi += -((-z)//n)
        lo = (lo*(q0 if lo >= 0 else q1))//U
        hi = -((-hi*(q1 if hi >= 0 else q0))//U)
    # |aE(n)| <= tau(n) sqrt(n) <= 2n, including bad Euler factors.
    tail = Q(4*uppow(q1,M+1), U-q1)
    l0,l1 = Q(lo,U)-tail, Q(hi,U)+tail
    assert 0 < l0 <= l1
    rt = isqrt(s*U*U)
    k0,k1 = Q(ds*ds*U,rt+1)/l1, Q(ds*ds*U,rt)/l0
    # h(-4t) = 2 sqrt(t) L(1,chi_{-4t})/pi. A miss requires
    # d=-3h and hence L(E_D,1)/(sqrt(t)*L(1,chi_D)^2) = J_s.
    j0,j1 = 36/(pi1*pi1*k1), 36/(pi0*pi0*k0)
    print("s =",s," conductor =", (20*s)**2, "tail <", Q(ceil(tail*10**24),10**24))
    print("  rational enclosures (lower numerator, upper numerator, denominator):")
    print("  L =",show(l0,l1)," K_s =",show(k0,k1)," J_s =",show(j0,j1))
```
