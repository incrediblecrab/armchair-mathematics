```python
from math import gcd, isqrt
from shutil import which
from sympy import primerange

def iroot(x, k):
    lo, hi = 0, 1 << ((x.bit_length() + k - 1)//k)
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**k <= x:
            lo = m
        else:
            hi = m
    return hi if hi**k <= x else lo

# Sharpen the previous joint bound using *all* 21 differences in each
# group of seven. On an interval of width R, their product is at most
# R^21 * 7^(7/2)/2^36: apply Hadamard to the evaluation matrix of
# T_j(2x-1), j=0,...,6, after rescaling to [0,1]. Each suffix bit
# agrees in at least nine pairs. The two interval widths have product
# at most 112q. Thus 2^72*kappa^21*w^24*v^12 <= 7^7*112^21*P^3.
for kap in (1, 2):
    pc = 56*112**11//kap**12
    joint = 7**7 * 112**21 * pc**3 // (2**72 * kap**21)
    tc = iroot(joint,36)
    wc = iroot(joint//29**12,24)
    weights = {}
    for p in primerange(2 if kap == 1 else 3, wc+1):
        d = p
        while d <= wc:
            weights[d] = p
            d *= p
    omissions = {1: ()}
    for d in weights:
        if d <= tc:
            omissions[d] = (d,)
            for e in weights:
                if d < e and d*e <= tc and weights[d] != weights[e]:
                    omissions[d*e] = (d,e)
    tw = tm = 0
    for t, ds in omissions.items():
        for w in weights:
            if (w < max(31,t) or gcd(w,t) != 1 or
                w**24 * max(29,t)**12 > joint):
                continue
            lim = 112*t//(kap*w)
            if lim:
                tw += 1
                tm += lim
    print("kappa, tcap, wcap, omission products, (t,w), (t,w,m):",
          kap, tc, wc, len(omissions), tw, tm)

# The full-mask sieve can use two independent difference-of-squares
# factorizations instead of factoring expressions containing P:
# split C=C1*C2 and t=t1*t2 into z-agreements and z-disagreements.
# The same-color pair's difference and sum divided by b are
# n*w*C1*C2, l*A*t1*t2; the z-pair's are M*w*A*C1*t1, L*C2*t2
# (interchange difference and sum for an opposite-color folded pair).
# Thus kappa*n*l,kappa*M*L <= 56, kappa*M*n*w*C1 <= 112*t2.
# Reducing the two squared roots modulo C2 and A respectively gives
# C2 | (l*t2)^2-(M*w*C1)^2, A | (L*t2)^2-(n*w*C1)^2.
# Both dividends are nonzero since w is coprime to l,L,t2.
# Probe for a local compiler to run this integer enumeration efficiently.
print("local C++ compiler:", which("g++") or which("clang++") or which("c++"))
```
