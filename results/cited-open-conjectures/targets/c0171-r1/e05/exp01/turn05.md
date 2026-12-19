```python
from fractions import Fraction as F
import sympy as sp

# Close the two remaining root degrees by choosing a violating cap A of
# minimum order for the same integer l. Protect one x-to-y height geodesic.
# Deleting ANY off-geodesic vertex of degree <=4 does not increase R
# (weak deletion, paper sec. 6.2). Keep only the component containing x.
# The protected path survives, and dist(x,y) stays h, so the new height
# is >=h. Its comparison broom therefore costs at least the old broom.
# This contradicts minimality. Thus EVERY off-geodesic vertex has degree
# >=5 in A, including off-geodesic neighbors of x. The cases k<=1 and
# h<=1 were settled separately and cannot be minimal violations.

# A vertex v has at most three neighbors on the geodesic, since their
# levels lie in {j-1,j,j+1}. Only y can have degree 1. Thus for D>=3
# the mean inverse square root of the neighbor degrees is at most
# ((D-3)/sqrt(5)+2/sqrt(2)+1)/D <= 9/20 + 11/(10D).
# For D=2 the rational upper bound is 1, which suffices.
a,b = F(9,20),F(11,10)
assert 5*a*a >= 1 and 2*F(71,100)**2 >= 1
assert 1+2*F(71,100)-3*a <= b and a+b/2 >= 1

# Recheck the maximum-score anchor argument with this sharper estimate.
# Maximize sqrt(deg(v))-dist(x,v). Set z=sqrt(D) at this anchor.
# Then M=max sqrt(degree) in its closed 2-ball is <=z+2.
# For z>=6 the local edge charge now gives
# I_r >= z^2/[1+(z+2)*(a+b/z^2)] >= z+13/10.
# Since (sqrt(2)-1)/sqrt(k)<3/10, this suffices at the anchor.
w=sp.symbols('w')
z=w+6
P=sp.Poly(z**4-(z+sp.Rational(13,10))*(
    z**2+(z+2)*(sp.Rational(9,20)*z**2+sp.Rational(11,10))),w)
assert all(c>0 for c in P.all_coeffs())
print("anchor certificate for D>=36, coefficients in sqrt(D)-6:",P.all_coeffs())

# Consequently a counterexample has no vertex at distance <=j with
# degree >=(6+j)^2. In particular M2<8. For the x-deleted reflection
# the criterion is 1-2u^2 >= L*u*(e-2u), where u=s/k.
# If e-2u<=0 the root term costs nothing (take e to be the exact
# threshold for the chosen l); otherwise increasing L and e is safe.
# The upper quadratic is certified by L^2*e^2 <= 8*(L-1).
def discriminant(label,L,e,maxM2,minp2):
    assert L>1 and L*L*minp2>=4*maxM2
    slack=8*(L-1)-L*L*e*e
    assert slack>0,(label,slack)
    print(label, "discriminant margin:",slack)

c=F(83,200) # upper bound on sqrt(2)-1
assert (1+c)**2>2
discriminant("k>=7, M2<=8",F(17,3),1+c/7,64,8)
discriminant("3<=k<=6, M2^2<=24",F(49,10),1+c/3,24,4)
discriminant("k=2, l>=2, M2^2<=17",F(33,8),1+c/2,17,4)

# For completeness also cover the entire real interval 1<=l<=2 in
# the root estimate (for integer l=1 Yang-Lu already suffices).
# Here z=sqrt((l+1)/(l+2)) <= 87/100 and the exact e is
# 2 - 1/(1+z) - (1-1/sqrt(2))/z. This increases with z.
zmax=F(87,100)
assert zmax**2>=F(3,4)
assert 2-1/(1+zmax)-F(29,100)/zmax <= F(57,50)
discriminant("k=2, 1<=l<=2, M2^2<=17",F(24,5),F(57,50),17,3)

# Failure now forces D>=18 within distance 2 if k=2, or D>=25
# if 3<=k<=6. Propagate by the full closed-ball reflection:
# D/(1+M*(a+b/D)) < j+1+T_k, T_k=sqrt(k)+(sqrt(2)-1)/sqrt(k).
# This forces degree > [(D/(j+1+T_k)-1)/(a+b/D)]^2 within j+2.
def trace(label, d, kmax, t):
    # T_k increases with integer k>=2; t bounds T_{kmax}.
    assert (kmax+c)**2 <= t*t*kmax
    j=2
    rows=[(j,d)]
    while d < (6+j)**2:
        m=(d/(j+1+t)-1)/(a+b/d)
        assert m>0
        q=m*m
        nxt=q.numerator//q.denominator+1
        assert nxt>d and j<16
        j,d=j+2,nxt
        rows.append((j,d))
    print(label, "forced (distance upper bound, degree lower bound):",rows,
          "last forbidden threshold:",(6+j)**2)

trace("k=2",18,2,F(171,100))
trace("3<=k<=6",25,6,F(21,8))
print("All root degrees covered: no minimal violating cap survives.")
```
