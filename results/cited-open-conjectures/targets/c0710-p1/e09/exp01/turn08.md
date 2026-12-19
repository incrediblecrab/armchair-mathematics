```python
from itertools import combinations
from math import gcd, prod
from fractions import Fraction
from sympy import primerange

# Translate the surviving Mordell-Weil residue into a bound on the actual
# step |q| of a 13-hit progression, without assuming its start is small.
M = prod([2,2,3,5,7,2,3,11,13,2,5,17,19,3,7,23,29,31,37,41,43,47])
assert M == 1549522252122998353200
A, B = 2605, 10404
L = 5 * (2**4 * 3**4 * 7**4 * 17**4 * 53**2)
C = max((1+B)**2, 4*(1+A+B))
assert L == 5*730036520179344 and C == 108264025

def double(P):
    x,z = P
    f = (x*x-B*z*z)**2
    g = 4*x*z*(x*x+A*x*z+B*z*z)
    d = gcd(f,g)
    return f//d,g//d

# h(P) = lim 4^-k log10 H(2^k P). Turn 6 gives
# log10 H(P) - log10(L)/3 <= h(P) <= log10 H(P) + log10(C)/3.
P = (-726,1)
for k in range(1,7):
    P = double(P)
    H = max(abs(P[0]), P[1])
    # Compute floor(log10(H^3/L)) exactly, without string conversion.
    z = H**3//L
    if not z:
        continue
    e = (z.bit_length()*30103)//100000
    while 10**e > z:
        e -= 1
    while 10**(e+1) <= z:
        e += 1
    assert 10**e*L <= H**3 < 10**(e+1)*L
    lower = Fraction(e,3*4**k)
    print("k", k, "floor(log10(H^3/L))", e, "certified h(G) >=", lower)

# With endpoint roots w<v, v-w>=12 and (v-w)(v+w)=54|q|.
# Hence every root in the window is <=9|q|/2, even after reflection.
# x(P)=102*(root at b+53)^2/(root at b)^2, so H(P)<=2066*q^2.
assert Fraction(102*81,4) < 2066 and 2066**3*C < 10**21
# P = T+2nG, |n| >= M, so 4*M^2*lower <= h(P) < 7+2log10|q|.
bound = (4*M*M*lower-7)/2
N = bound.numerator//bound.denominator
print("Both unresolved sextets: every 13-hit step satisfies |q| > 10^", N, sep="")
print("Hence the number of decimal digits of |q| is at least", N+1)

# Check one possible route around the genus-two ranks: are there two
# different quartets projecting to Q-isogenous elliptic curves? Good
# reduction counts differing at even one prime certify non-isogeny.
for I in [(0,1,3,51,52,54), (0,1,2,51,53,54)]:
    Js = list(combinations(I,4))
    pairs = list(combinations(Js,2))
    used = []
    for p in map(int,primerange(5,200)):
        if len(set(d%p for d in I))!=len(I):
            continue
        sq = {x*x%p for x in range(1,p)}
        counts = {}
        for J in Js:
            # The monic quartic model has two rational points at infinity.
            vals = [prod(x+d for d in J)%p for x in range(p)]
            counts[J] = 2+sum(1 if z==0 else 2 if z in sq else 0 for z in vals)
        prev = len(pairs)
        pairs = [(J,K) for J,K in pairs if counts[J]==counts[K]]
        if prev != len(pairs):
            used.append((p,len(pairs)))
        if not pairs:
            break
    print("I",I,"undistinguished pairs after each effective prime:",used,
          "remaining:",pairs)
```
