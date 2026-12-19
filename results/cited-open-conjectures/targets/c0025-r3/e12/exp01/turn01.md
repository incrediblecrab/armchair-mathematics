```python
from fractions import Fraction as Q
from math import gcd, prod
from itertools import accumulate

N = 48
threshold = Q(89, 325)
rho = Q(3, 2)

# F[k][s]: scalar-primary partition mass of size s and first column k.
# Removing that column contributes 2^(-k^2)/P[k-j], j the next column.
P = [Q(1)]
for k in range(1, N + 1):
    P.append(P[-1] * (1 - Q(-1, 2)**k))
F = [[Q(0)] * (N + 1) for _ in range(N + 1)]
F[0][0] = Q(1)
for s in range(1, N + 1):
    for k in range(1, s + 1):
        F[k][s] = sum(F[j][s-k] / P[k-j]
                      for j in range(min(k, s-k) + 1)) / 2**(k*k)

A = [sum(row[s] for row in F) for s in range(N + 1)]
assert A == [Q(1, 2**s) / P[s] for s in range(N + 1)]
assert all(x >= 1 for x in P)

# No part one means the first two columns are equal.
B_non = [Q(1)] + [
    sum(F[k][s-k] / 2**(k*k) for k in range(1, s//2 + 1))
    for s in range(1, N + 1)
]
B_iso = [Q(1), Q(1, 3)] + [Q(0)] * (N - 1)

def mul(x, y):
    return [sum(x[j]*y[s-j] for j in range(s+1)) for s in range(N+1)]

# D(1)=1/A(1)=prod_{i>=1}(1+(-1/2)^i).
d = prod(1 + Q(-1, 2)**i for i in range(1, N+1))
eps = Q(1, 2**N)
dlo, dhi = d*(1-eps), d/(1-eps)

# Weighted absolute coefficient norm at rho:
# ||B|| <= A(rho) <= 4 since a_s=2^-s/P[s] and P[s]>=1 by pairing.
# ||1/A|| <= prod_i(1+rho/2^i); bound the tail after i=2 by
# 1/(1-sum_{i>=3}rho/2^i). The same norm bounds the twists of R.
M = 4*(1+rho/2)*(1+rho/4)/(1-rho/4)
assert M == Q(77, 5)
def error(n):
    return M**3 * (2 + 1/rho) / rho**n

def floor_scaled(x, scale):
    return (x*scale).__floor__()
def ceil_scaled(x, scale):
    return (x*scale).__ceil__()

for name, B in [('nonsingular', B_non), ('isotropic', B_iso)]:
    R = []
    for s in range(N+1):
        R.append(B[s] - sum(A[j]*R[s-j] for j in range(1, s+1)))
    cube = mul(mul(R, R), R)
    # Twice the real part of omega^(j+2k) is 2 if j=k mod 3, else -1.
    twist2 = [sum(R[j]*R[s-j]*(2 if (2*j-s)%3 == 0 else -1)
                  for j in range(s+1)) for s in range(N+1)]
    correction = mul(R, twist2)
    assert all(not correction[s] for s in range(N+1) if s%3)
    delta = [v+w for v,w in zip(accumulate(cube), correction)]
    if name == 'nonsingular':
        assert delta[5] == Q(5593, 12672)
    for n in range(4, N+1):
        order = 2**(n*(n-1)//2)*prod(2**j-(-1)**j for j in range(1,n+1))//(3*gcd(3,n))
        assert 0 <= delta[n] <= 1 and (delta[n]*order).denominator == 1

    # B <= A coefficientwise, so at t=1 its omitted tail is <= 2^-N.
    blo = sum(B)
    bhi = blo + (eps if name == 'nonsingular' else 0)
    Llo, Lhi = (blo*dlo)**3, (bhi*dhi)**3
    scale = 10**9
    print(name)
    for n in (4,5,6,7,9):
        print(' n, delta:', n, delta[n])
    least = min(delta[4:])
    print(' finite minimum:', least, 'at', [n for n in range(4,N+1) if delta[n]==least])
    print(' limit enclosed, units of 10^-9:', floor_scaled(Llo,scale), ceil_scaled(Lhi,scale))
    for label, target in [('threshold', threshold), ('finite minimum', least)]:
        cutoff = next((n for n in range(4, N+2) if Llo-error(n)>target), None)
        print(' first certified tail rank above', label, ':', cutoff)
    print(' lower bound for all n >= 49, units of 10^-9:', floor_scaled(Llo-error(N+1),scale))
```

