```python
from math import isqrt
import sympy as sp

# An order-and-cycle-rank certificate for the high terminal degrees left
# by turn 3. All comparisons below are exact.
rt = sp.sqrt
c = rt(2) - 1
u = 2 - rt(2)
gamma1 = 1 + 1/rt(2) - 2/rt(5)
gamma2 = 3*(1/rt(2) - 1/rt(5))
assert (gamma1 - gamma2).is_positive

# d is the degree of the OTHER terminal b AFTER peeling, not its
# original degree. From turn 3 a hit requires d>=9 and h/2+c < E.
# For d>=9 the following upper bound on E increases with d.
def first_possible_degree(h):
    g = gamma1 if h == 1 else gamma2
    # E = u*(d/sqrt(5)+g)/sqrt(d); square both positive sides.
    def possible(d):
        x = u**2*(d/rt(5)+g)**2 - d*(sp.Rational(h,2)+c)**2
        return bool(x > 0)
    lo, hi = 8, 9
    while not possible(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        m = (lo+hi)//2
        if possible(m): hi = m
        else: lo = m
    return hi

# For q>=3, identify the two ORIGINAL terminals in ONE block.
# No loop or parallel edge results; its Randic index is exactly W.
# Put A=order-1 and C=cycle rank of this folded graph.
#
# The length-T path P from s contains only one neighbor of s and at
# most two of b if b is on P, three if b is outside. The original
# terminal neighborhoods are disjoint, both of size at least d.
# Counting their vertices outside P gives A >= T+2d-4.
#
# In the peeled block let z be the number of P-neighbors of b.
# If b is on P, there are t>=d-z off-path vertices, all of degree
# >=5. At least d-z edges cross to P. The excess over a tree is
# >=(5t+d-z)/2-t >=2(d-z)>=2d-4.
# If b is outside P, take t to exclude b: t>=d-z, z<=3. At least
# (5t+d+z)/2 edges are outside the path edge set, giving excess
# >=(3t+d+z)/2-1 >=2d-z-1>=2d-4.
# Restoring peeled vertices cannot decrease cycle rank; folding adds
# one. Thus C>=2d-3. Hong and Favaron-Maheo-Sacle from the paper give
# W² >= (A+C)²/(A+2C), increasing in each argument.
def certified(q,h,d):
    A, C = q+h+2*d-4, 2*d-3
    return 16*(A+C)**2 >= (2*q+h)**2*(A+2*C)

print("h, first possible peeled d, all q through Q excluded")
for h in [*range(1,13),20,50]:
    d = first_possible_degree(h)
    q = 3
    while certified(q,h,d):
        q += 1
    print(h, d, q-1)

# Uniform cone, without a cutoff on h. For q>=3, A,C>=2(d-2),
# hence 4W >= 4 sqrt(8/3)*sqrt(d-2).
# Write h < 2u*(sqrt(d/5)+gamma1/sqrt(d))-2c and choose L
# to cancel the sqrt(d) terms. The residual lower bound for 4W-L*h
# is smallest at d=9, since sqrt(d)-sqrt(d-2) and 1/sqrt(d) decrease.
a = 4*rt(sp.Rational(8,3))
L = a*rt(5)/(2*u)
residual = 2*L*c - 2*a/(3+rt(7)) - 2*L*u*gamma1/3
assert bool(residual > 4)
slope = sp.radsimp((L-1)/2)
print("For every h>=1 a hit requires q > 2 + h times", slope)
print("The slope is strictly between 5.7 and 5.8:",
      bool(sp.Rational(57,10)<slope<sp.Rational(58,10)))

# q=1,2: asymmetric equal-degree terminals cannot both be universal,
# so original block order is >=d+2. On the four-copy ring the paper's
# order bound gives 4W>=sqrt(4d+3)>2sqrt(d). Meanwhile h<(2/3)sqrt(d)
# and 4<=4sqrt(d)/3 for d>=9, so 4W>2q+h here as well.
assert bool(2*u*(1/rt(5)+gamma1/9) < sp.Rational(2,3))
print("q=1,2 excluded for all h; h=0 already excluded for every q.")
```
