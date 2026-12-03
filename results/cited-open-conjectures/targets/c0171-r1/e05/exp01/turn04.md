```python
from fractions import Fraction as F
from math import isqrt
import sympy as sp

# Keep one x-to-y height geodesic and every neighbor of x. Repeatedly
# strip any other leaf. This lowers R even with the external leaves
# present, preserves h and k, and leaves no degree-one vertex except
# possibly y and neighbors of x. Work with this stripped cap.
#
# Write s=sum_{u~x} 1/sqrt(d_u), t=1/sqrt(2), and
# s0=(k-1)/2+t. If s>=s0, turns 1 and 3 already prove the comparison.
# Henceforth s<s0 and h,k>=2.
#
# NEW reflection: glue two copies of A along the FULL closed r-ball,
# including x. Let I_r be the original weight of edges inside the ball.
# Shared degrees never decrease, so 2R(A)-R(reflection) >= I_r.
# The two copies of y are at distance >=2(h-r). Yang-Lu therefore
# certifies the broom inequality if I_r >= r-1+T, where
# T=2s/sqrt(k)+2[(l+t)/sqrt(l+1)-(l+s)/sqrt(l+k)].
# T increases in s. At s0 the bracket is nonpositive by turn 1; hence
# T <= T_k = sqrt(k)+(sqrt(2)-1)/sqrt(k), for ALL real l>=1.

# LOCAL WEIGHT: take a vertex v of degree D at distance j from x;
# M=max sqrt(degree) in its closed 2-ball, r=min(j+2,h).
# Charge each u~v the amount 1/[sqrt(d_u)*(M+sqrt(d_u))] on each of
# its incident edges. No edge is overcharged: for endpoint square roots
# a,b<=M, b/(M+a)+a/(M+b)<=1 since a^2+b^2-ab<=M^2.
# Jensen gives I_r >= D/(1+M*z), z=mean_{u~v} 1/sqrt(d_u).
# If v!=x at most one neighbor (y) can be a leaf, so
# z <= 1/sqrt(2)+(1-1/sqrt(2))/D. If v=x, s<s0 gives this too.
#
# Choose an anchor v maximizing sqrt(D)-j. Then M<=sqrt(D)+2 and
# sqrt(D)>=sqrt(k)+j. Every anchor of degree >=169 finishes the proof:
# the following rational polynomial verifies I_r >= sqrt(D)+13/10,
# which exceeds j+1+T_k. Coefficients in sqrt(D)-13 are nonnegative.
w = sp.symbols("w")
z = w+13
p = sp.Poly(z**4-(z+sp.Rational(13,10))*(
    z**2+(z+2)*(sp.Rational(71,100)*z**2+sp.Rational(3,10))), w)
assert all(a>0 for a in p.all_coeffs())
print("large-anchor polynomial, descending coefficients:", p.all_coeffs())

# SHARPEN THE FIRST REFLECTION of turn 3, with x removed. Write M2
# for max sqrt(degree) within distance 2 of x in A. A neighbor of
# degree d has a forward and b lateral edges, a+b=d-1; its reflected
# degree is 2a+b. Put rho=d/(2a+b). On lateral edges use
# sqrt(rho_u*rho_v)<=(rho_u+rho_v)/2. Its contribution to
# 2W-R(H1) is at least
# [2a(1-sqrt(rho))+b(1-rho/2)]/(M2*sqrt(d))
# >= (d-2)/(2*M2*sqrt(d)), since 2(1-sqrt(rho))>=1-rho.
# Isolated reflected leaves have zero contribution and satisfy the bound.
# Cauchy gives 2W-R(H1) >= (k^2/s-2s)/(2*M2).
#
# Set u=s/k, e=1+(sqrt(2)-1)/k. By turn 1 it now suffices that
# 1-2u^2 >= L*u*(e-2u), L=2*M2/sqrt(k+1). Here e-2u>0,
# so ANY larger L works if its quadratic discriminant is nonpositive.
# Otherwise M2 must be large; propagate that forced degree outwards.

U = 10**9
def sqrt_bounds(q):
    q = F(q)
    v = isqrt(q.numerator*U*U//q.denominator)
    a = F(v,U)
    return a, a if a*a==q else a+F(1,U)

# For k>=32, M2<15 would be necessary: otherwise the anchor has
# sqrt(D)-j>=15-2=13, so D>=169. Taking L=53/10 uniformly suffices.
L = F(53,10)
assert L*L*33 >= 4*225
assert L*L*(1+F(415,1000*32))**2 < 8*L-8
print("all k>=32 certified, without any upper limit on h, degrees, or l")

def initial_degree(k):
    e = 1+F(415,1000*k)
    last = 0
    for d in range(1,2000):
        L = 2*sqrt_bounds(F(d,k+1))[1]
        if L>1 and L*L*e*e <= 8*L-8:
            last = d
        elif last:
            break
    assert last
    return last+1

def propagate(k):
    d = initial_degree(k)
    j = 2
    t = sqrt_bounds(k)[1]+F(415,1000)/sqrt_bounds(k)[0]
    trace = [(j,d)]
    while d < (13+j)**2:
        # Failure of the full-ball certificate forces a larger degree
        # within two more layers. All divisions round against ourselves.
        avg = F(708,1000)+F(293,1000*d)
        m = (d/(j+1+t)-1)/avg
        forced = max(0,m)**2
        nxt = forced.numerator//forced.denominator+1
        if nxt<=d:
            return False,trace
        d,j=nxt,j+2
        trace.append((j,d))
    return True,trace

out={k:propagate(k) for k in range(2,32)}
print("additional root degrees universally certified:", [k for k,(ok,_) in out.items() if ok])
print("unresolved root degrees and forced (layer,degree) traces:",
      {k:v for k,(ok,v) in out.items() if not ok})
print("first three successful growth certificates:",
      [(k,v) for k,(ok,v) in out.items() if ok][:3])
```
