```python
from fractions import Fraction as Q

N = 256
T, E, D = Q(1, 2**40), Q(5, 8), Q(5, 8)
T18, T12 = Q(1, 32), Q(1, 2**20)
assert T18**8 == T12**2 == T
M = (2*N + 1)**3
d = 2*M + 1  # real solenoidal Fourier dimension, including three mean components
h, q = E/2**29, E/128
assert M*d**2*h**4 <= q**4  # node rounding: ||error||_4 <= M^(1/4) sqrt(d) h
assert Q(24, N) <= Q(71, 128)**4
rho = E*Q(71, 128) + 6*E*T18 + q  # one time interval, D=E
assert 1 + 24*N <= 80**2
beta = 16*T18                  # L4 x L4 -> C_t L4
mu = 128*T12*(80*E)            # one factor is a center in L-infinity
R = Q(7, 8)
lip = 2*mu + 2*beta*R
radius = R - beta*R**2 - mu*(2*R + 3*E)
assert lip < 1 and rho < radius
print("modes, dimension, number of nodes per path:", M, d, 2)
print("beta, mu, Lipschitz constant:", beta, mu, lip)
print("cover error, certified radius, slack:", rho, radius, radius-rho)
print("maximum zero-center radius from this beta:", 1/(4*beta))
```
