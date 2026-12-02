```python
from fractions import Fraction
from itertools import product
from math import comb
import sympy as sp

# For a single mark in column i put R(z)=Delta(J+z e_i).
# At a tie j_(i+1)=j_i+1 normalize by -R'(1); otherwise use R(1).
# In z=1+t the normalized R is (-t)^tie * product_l(1+u_l*t).
# The exact one-mark multiplier is multiaffine in the reciprocal gaps u_l.
def extrema(r, i, tie):
    D = comb(r, 2)
    L = list(range(2, i+2))
    R = [-j for j in range(1, r-i-tie)]
    den = L + R
    # In each reciprocal interval the endpoints are 0 and 1/v.
    # Common positive denominator allows the entire search to use integers.
    scale = 1
    for v in den:
        scale *= abs(v)
    low = high = None
    worst = None
    for bits in product(range(2), repeat=len(den)):
        p = [0,-1] if tie else [1]
        for v, bit in zip(den,bits):
            c, s = abs(v), bit*(1 if v>0 else -1)
            p = [c*a+s*b for a,b in zip(p+[0],[0]+p)]
        p += [0]*max(0,4-len(p))
        # p[t] is scale times R^(t)(1)/(normalizer*t!).
        # Compute twice Q: the factors at shifts 2,3 are exact evaluations
        # of this same polynomial at t=1,2, even if they vanish or change sign.
        q2 = ((2*comb(D,3)-2*D-1)*p[0] + 2*(1-comb(D,2))*p[1]
              + 2*D*p[2] - 2*p[3] + 2*(D+1)*sum(p)
              - 4*sum(k*c for k,c in enumerate(p)) - sum(c<<k for k,c in enumerate(p)))
        if low is None or q2 < low:
            low, worst = q2, bits
        if high is None or q2 > high:
            high = q2
    return Fraction(low,2*scale), Fraction(high,2*scale), worst

for r in range(1, 13):
    for tie in (0,1):
        a = [(extrema(r,i,tie),i) for i in range(r-tie)]
        if a:
            (lo,_,bits),i = min(a,key=lambda z:z[0][0])
            print("r,tie",r,tie,"box minimum",lo,"maximum",max(z[0][1] for z in a),
                  "minimizing (i,corner)",(i,bits) if lo<0 else "-",flush=True)

# Uniform tail: use |u_l|<=1. At t=1,2 the right-hand factors have
# absolute value <=1; on the left their product telescopes, bounded by
# A=(r+1)/2 and B=(r+1)(r+2)/6. These bounds still hold with a factor
# omitted, so the first derivative at t=1 is at most m*A for m factors.
# The unsigned Taylor coefficient of degree k at t=0 is at most C(m,k).
r,z = sp.symbols("r z")
D = r*(r-1)/2
A = (r+1)/2
B = (r+1)*(r+2)/6
def C(n,k):
    return sp.prod(n-h for h in range(k))/sp.factorial(k)

# No tie: R(2)>=0, so discard that positive contribution.
m=r-1
bound0 = C(D,3)-D-sp.Rational(1,2) - (C(D,2)-1)*m - D*C(m,2)-C(m,3)-2*m*A-B/2
# Tie: with U(t)=prod(1+u_l*t), twice-normalization removed,
# Q = C(D,2)-1 - D U'(0) + U''(0)/2 -(D-1)U(1)+2U'(1)+U(2).
m=r-2
bound1 = C(D,2)-1 - D*m - C(m,2) - (D-1)*A - 2*m*A-B
for tie, bound in enumerate([bound0,bound1]):
    for cutoff in range(4,30):
        coeffs=sp.Poly(bound.subs(r,z+cutoff),z).all_coeffs()[::-1]
        if all(c>0 for c in coeffs):
            print("uniform one-mark bound: tie",tie,"r >=",cutoff,
                  "positive coefficients in r-cutoff, ascending",coeffs,flush=True)
            break
```
