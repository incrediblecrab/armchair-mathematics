```python
from fractions import Fraction as F
from math import ceil
import numpy as np
from mpmath import iv
from mpmath.libmp import to_int, round_floor, round_ceiling

# Can the fixed K=1024 tail model from turn 15 admit arbitrarily good fits?
# Its meromorphic zeta factor is exactly
# G(s) = sum_{n<K} n^(-s) + K^(-s) (1/2 + K/(s-1)).
K, D = 1024, 2**40
r = F(1, 2**31)
L = np.log(np.arange(1, K, dtype=float))
LK = np.log(float(K))

def jet(s):
    v = np.exp(-s*L)
    a = np.exp(-s*LK)
    p = .5 + K/(s-1)
    return sum(v) + a*p, -np.dot(L, v) + a*(-LK*p - K/(s-1)**2)

# Floating point proposes a center only. Select the most discriminating disk.
candidates = []
for t in (14.135, 21.022, 25.011, 30.425, 32.935, 37.586, 40.919,
          43.327, 48.005, 49.774, 52.970, 56.446, 59.347, 60.832):
    s = .5 + 1j*t
    for _ in range(6):
        f, fp = jet(s)
        s -= f/fp
    if .5 + float(2*r) < s.real < 1 and abs(s.imag-t) < .01:
        candidates.append(((2*s.real-1)/abs(s-1)**2, s))
_, z = max(candidates, key=lambda x: x[0])
x, y = F(round(z.real*D), D), F(round(z.imag*D), D)
assert F(1,2) < x-r and x+r < 1 and 2 < y-r

iv.dps = 65
def ivq(q):
    return iv.mpf(q.numerator)/q.denominator
c = iv.mpc(ivq(x), ivq(y))
g = gp = iv.mpc(0)
for n in range(1, K):
    l = iv.log(iv.mpf(n))
    v = iv.exp(-c*l)
    g += v
    gp -= l*v
l = iv.log(iv.mpf(K))
v = iv.exp(-c*l)
p = ivq(F(1,2)) + K/(c-1)
g += v*p
gp += v*(-l*p - K/(c-1)**2)

def bracket(a):
    T = 10**15
    low, high = (a*T)._mpi_
    return F(to_int(low, round_floor), T), F(to_int(high, round_ceiling), T)

_, gmax = bracket(abs(g))
dpmin, dpmax = bracket(abs(gp))
# Throughout the disk: |s-1|>1, Re(s)>0, and log K<7.
# Twice differentiating the finite formula bounds |G''| by
# (K-1)*49 + 49*(K+1/2) + 14*K + 2*K < 120000.
assert iv.exp(iv.mpf(7)) > K
M = 120000
assert gmax + M*r*r/2 < dpmin*r
print("Rouche disk: center", x, "+ i *", y, "radius", r)
print("|G(c)| <=", gmax, "; |G'(c)| in", dpmin, dpmax)
# Every normalized polynomial fit to THIS model has excess at least
# (2 Re(s)-1)/|s-1|² for the enclosed zero. Round the bound down.
gap = (2*(x-r)-1)/(1+(y+r)**2)
print("fixed-model squared error floor >", F(int(10**15*gap), 10**15))

# Verify that this disk does NOT furnish an actual zeta counterexample.
# Euler--Maclaurin through B4 gives zeta = G + s K^(-s-1)/12
# - (s)_3 K^(-s-3)/720 + remainder. Since |B4({u})| <= 1/30,
# |remainder| <= |(s)_4| K^(-Re(s)-3)/(720*(Re(s)+3)).
J = ceil(y+r)+5
lead_min = (y-r)/(12*K**2)             # Re(s)<1
tail_max = (F(J**3,720) + F(J**4,720*3))/(K**3*32)  # Re(s)>1/2
model_max = gmax + dpmax*r + M*r*r/2
margin = lead_min-tail_max-model_max
assert margin > 0
print("true |zeta| throughout same disk >",
      F(int(margin*10**12), 10**12))
```
