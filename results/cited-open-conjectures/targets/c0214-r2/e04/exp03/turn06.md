```python
from fractions import Fraction as Q
from math import comb, factorial, lcm
import numpy as np
import sympy as sp

# A new simplification: put B(x)=Delta C(x), A(x)=Delta B(x),
# treating the four rows as vector coordinates and using exterior products.
# p(t)=sum_{y<=t} B(y) wedge C(y); the sums start at 1.
# Then sum_{x<=t} A(x) wedge p(x) = B(t+1) wedge p(t):
# their backward differences agree since B(x) wedge Delta_back p(x)=0.
# Summing again gives E(t)=C(t+2) wedge p(t), since
# C(x+1)=C(x)+B(x). In particular E(0)=0.
# The exceptional cut F1(t)=sum_{v<=t} F2(v) is exactly
# B(t+2) wedge E(t), where F2(t)=A(t+1) wedge E(t):
# the extra product-rule term is B(t+1) wedge B(t+1) wedge p(t)=0.
# Hence the same quadratic for H DOES extend to m=1 in this family.

def closed_parts(a,b):
    # For s=1,2,3, the surviving scalar sum is
    # J_s=[t] sum_{x=1}^t C_top(x)*(B_lower(x-1)+B_lower(x)),
    # with B_lower(x)=binom(x+b-3,b-s). It supplies W=-J_1,
    # V=-(b-1)J_1, U=(b-1)J_2-J_3.
    K = Q(6*factorial(a-4), factorial(a))
    J = [(-1)**s * Q(factorial(b)*factorial(a-s-1)*(a-b-s-1),
                      factorial(a+b-s+1)) - (K if s==3 else 0)
         for s in (1,2,3)]
    return K, (b-1)*J[1]-J[2], -J[0]

def chain_values(a,b):
    lam = (a,b,b-1,b-2)
    dims = tuple(x+1 for x in lam)
    r,s,u,v = np.ogrid[tuple(slice(n) for n in dims)]
    valid = ((r>s)|(s==0)) & ((s>u)|(u==0)) & ((u>v)|(v==0))
    # Reverse strict chains compute all m in a single run.
    C = np.zeros(dims,dtype=object)
    C[lam] = 1
    n = sum(lam)-1
    D = lcm(*range(1,n+1))
    nums = [0]*b
    for k in range(1,n+1):
        nxt = C[::-1,::-1,::-1,::-1]
        for ax in range(4):
            nxt = nxt.cumsum(axis=ax)
        C = nxt[::-1,::-1,::-1,::-1] - C
        C[~valid] = 0
        w = (-1)**(k-1)*(D//k)
        for i,c in enumerate(C[1:b+1,0,0,0]):
            nums[i] += w*c
    return [Q(n,D) for n in nums]

count = 0
for b in range(3,15):
    for h in (1,2,3,4,7):
        a = b+h
        K,U,W = closed_parts(a,b)
        direct = chain_values(a,b)
        for m,v in enumerate(direct,1):
            pred = U+(comb(b,2)-comb(m,2))*W
            assert v == pred and v > 0, (a,b,m,v,pred)
            count += 1
print("Independent strict-chain checks of closed formula:",count,flush=True)

# Exact positivity certificate: H/K = 1+R/(6*binom(a+b,b)).
# For h>=4 all three summands in R are nonnegative.
# For h=1,2,3 minimize in m according to the sign of h-2.
# Bound the binomial below by the first three Vandermonde terms.
x = sp.symbols("x", nonnegative=True)
b = x+3
for h in (1,2,3):
    a = b+h
    T = b*(b-1)/2 if h==1 else 0
    R = ((b-1)*(a-3)*(a+b)*(h-3)
         +(a+b)*(a+b-1)*(h-4)+T*(a-2)*(a-3)*(h-2))
    lb = 6*(1+a*b+a*(a-1)*b*(b-1)/4)+R
    poly = sp.Poly(lb, x)
    print("h =",h,"lower bound for 6*binom(a+b,b)*min(H)/K at b=x+3:",
          poly.as_expr(),flush=True)
    assert all(c>0 for c in poly.all_coeffs())

# Check the scalar summation reduction separately. Expanding the second
# binomial about x=4 gives one sum indexed by l=j-d, d=n-(b-s).
# In its extension to j=0,...,n the degree-two quotient cancels, leaving
# the alternating beta integral. The only omitted nonzero term is j=0,d=4.
def scalar(a,n,d):
    A = a*(a-1)*(a-2)
    return sum(((-1)**(j-d+3)*Q(comb(n,j)*(j-d+1)*(j-d+2)*(j-d+3),
                                  A*(a+j-d+1)) for j in range(d,n+1)), Q())
for a in range(4,32):
    for b0 in range(3,a):
        K,U,W = closed_parts(a,b0)
        for s in (1,2,3):
            for n,d in ((b0,s),(b0+1,s+1)):
                expected = (-1)**d * Q(factorial(n)*factorial(a-d),
                                        factorial(n+a-d+1)) - (K if d==4 else 0)
                assert scalar(a,n,d) == expected
print("Individual alternating beta sums agree, including the d=4 correction.")
```
