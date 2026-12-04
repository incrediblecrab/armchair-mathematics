```python
from fractions import Fraction
from itertools import accumulate

# Scaled by 2, the tent is affine between the integer knots n, 2n, 4n.
def tent2(x, n):
    return max(0, min(2*(x-n), 4*n-x))

def segment12(length, p, q):
    # p and q are twice the endpoint values; returns 12 times the integral.
    return length * (p*p + p*q + q*q)

N = 2**17
mu = [1] * (N+1)
mu[0] = 0
composite = bytearray(N+1)
for p in range(2, N+1):
    if not composite[p]:
        for n in range(p, N+1, p):
            composite[n] = 1
            mu[n] = -mu[n]
        for n in range(p*p, N+1, p*p):
            mu[n] = 0

def make_filter(c):
    M = list(accumulate(c))
    S = list(accumulate(n*v for n, v in enumerate(c)))
    def B(x, d):  # d times the primitive at x/d
        k = x//d
        return x*M[k] - d*S[k]
    return lambda x: 2*B(x, 1) - 3*B(x, 2) + B(x, 4)

H2 = make_filter(mu)
U2 = make_filter(list(map(abs, mu)))

def energy12(f, X):
    p = f(X)
    total = 0
    for x in range(X+1, 2*X+1):
        q = f(x)
        total += segment12(1, p, q)
        p = q
    return total

def diagonal12(X):
    total = 0
    for n in range(X//4+1, 2*X):
        if mu[n]:
            for a, b in ((n, 2*n), (2*n, 4*n)):
                l, r = max(X, a), min(2*X, b)
                if l < r:
                    total += segment12(r-l, tent2(l, n), tent2(r, n))
    return total

assert all(H2(x) == sum(mu[n]*tent2(x,n) for n in range(1,x))
           for x in range(129))
assert Fraction(energy12(H2, 4), 12) == Fraction(391, 6)
print("H(4),...,H(8):", *(Fraction(H2(x),2) for x in range(4,9)))
print("X=4: integral, diagonal, ordered signed off-diagonal:",
      *(Fraction(v,12) for v in (energy12(H2,4), diagonal12(4),
                                  energy12(H2,4)-diagonal12(4))))
print("X  integral/X^4  diagonal/X^4  signed_off/X^4  abs_off/X^5 (rounded)")
for j in range(2, 17):
    X = 2**j
    e, d, u = energy12(H2,X), diagonal12(X), energy12(U2,X)
    assert abs(e-d) <= u-d
    print(X, *(f"{float(Fraction(v, 12*X**k)):.8f}"
               for v,k in ((e,4),(d,4),(e-d,4),(u-d,5))))
```
