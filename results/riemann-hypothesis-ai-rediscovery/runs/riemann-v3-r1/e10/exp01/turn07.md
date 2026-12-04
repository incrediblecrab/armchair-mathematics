```python
from fractions import Fraction as Q
from math import isqrt
import numpy as np

J = 20
limit = 2 ** (J + 1)
prime = np.ones(limit + 1, dtype=bool)
prime[:2] = False
for p in range(2, isqrt(limit) + 1):
    if prime[p]:
        prime[p*p::p] = False
mob = np.ones(limit + 1, dtype=np.int8)
mob[0] = 0
for p in map(int, np.flatnonzero(prime)):
    mob[p::p] *= -1
    if p*p <= limit:
        mob[p*p::p*p] = 0  # Multiples of p², not all multiples of p from p² onward.
mu = memoryview(mob)
assert list(mu[:11]) == [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1]
for n in range(1, 1001):
    assert sum(mu[d] for d in range(1, n+1) if n % d == 0) == int(n == 1)

def parent(lo, h):
    # All weights have denominator h^3. Count the central knot only once.
    c = mu[lo+h]
    E, O, D = c*h**3, 0, c*c*h**6
    for k in range(1, h):
        a, b = mu[lo+k], mu[lo+2*h-k]
        e, o = k*k*(3*h-2*k), k*k*(h-k)
        E += (a+b)*e
        O += (a-b)*o
        D += (a*a+b*b)*(e*e+3*o*o)
    return E, O, D

def direct(lo, L):
    raw = m = n = slope = y = 0
    for k in range(L):
        slope += mu[lo+k]
        z = y + slope
        raw += y*y+y*z+z*z
        m += y+z
        n += 3*k*(y+z)+y+2*z
        y = z
    # raw = 3∫A², m = 2∫A, n = 6∫tA, after subtracting an affine prefix.
    return Q(4*L**3*raw - 3*(L*m)**2 - (2*n-3*L*m)**2, 12*L**3)

assert direct(4, 2) == direct(6, 2) == Q(1, 24)
assert direct(4, 4) == Q(1, 12)
first_node = first_root = first_shell = None
positive_shells, ratios = [], []
for j in range(1, J + 1):
    X, H = 2**j, 2**(3*j//4)
    signed = diag = Q(0)
    h = H
    while 2*h <= X:
        S = D = 0
        for lo in range(X, 2*X, 2*h):
            e, o, d = parent(lo, h)
            s = e*e + 3*o*o
            S += s
            D += d
            if s > d:
                witness = (X, lo, h, e, o, d, Q(s-d, 24*h**3))
                if first_node is None:
                    first_node = witness
                if 2*h == X and first_root is None:
                    first_root = witness
        signed += Q(S, 24*h**3)
        diag += Q(D, 24*h**3)
        h *= 2
    leaf = sum(direct(lo, H) for lo in range(X, 2*X, H))
    assert signed + leaf == direct(X, X), (j, signed, leaf, direct(X, X))
    assert 0 <= leaf <= Q(X*H**4, 20)
    assert 0 <= diag <= Q(X*(X**3-H**3), 336)
    if signed > diag:
        positive_shells.append(j)
        if first_shell is None:
            first_shell = (X, H, signed, diag)
    if diag:
        ratios.append((signed/diag, X))
    if j in (2, 10, 15, 20):
        print("X,H; floors of 10^12/X^4 times (coarse, diagonal, leaves):",
              X, H, tuple(10**12*v//X**4 for v in (signed, diag, leaf)))
print("First positive node (X,lo,h,E_num,O_num,D_num,excess):", first_node)
print("First positive root:", first_root)
print("First positive shell (X,H,coarse,diagonal):", first_shell)
print("Exponents with positive shell off-diagonal:", positive_shells)
print("Maximum coarse/diagonal, with X:", max(ratios))
```
