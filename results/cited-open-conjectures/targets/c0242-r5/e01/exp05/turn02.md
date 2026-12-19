```python
from math import comb
from fractions import Fraction
import sympy as s

m, t, h, b = s.symbols("m t h b", integer=True, positive=True)
def simp(v):
    return s.factor(s.combsimp(v))

def C(m, t):
    return s.binomial(2*m, m+t)

def D(m, t):
    return (2*t+1)*s.factorial(2*m)/(s.factorial(m-t)*s.factorial(m+t+1))

# Group the eight signed offsets into four adjacent differences with signs +--+.
assert simp(C(m,t+1)/C(m,t) - (m-t)/(m+t+1)) == 0
assert simp(D(m,t)/C(m,t) - (2*t+1)/(m+t+1)) == 0
x = t*(t+1)
row_ratio = simp(D(m-1,t)/D(m,t))
assert s.factor(row_ratio - (m*(m+1)-x)/(2*m*(2*m-1))) == 0
print("D_(m-1)(t)/D_m(t) =", row_ratio)

# If both sums vanish, the signed weights w_t = sign_t D_m(t)
# annihilate 1 and x_t. They also annihilate U_t=(2t+1)/D_m(t).
T = (h, h+3, h+b, h+b+3)
sign = (1, -1, -1, 1)
print("sum w_t U_t =", s.expand(sum(e*(2*z+1) for e,z in zip(sign,T))))
U = (2*t+1)/D(m,t)
u_ratio = simp(U.subs(t,t+1)/U)
slope_over_U = s.factor((u_ratio-1)/(x.subs(t,t+1)-x))
curvature_over_U = s.factor(u_ratio*slope_over_U.subs(t,t+1)-slope_over_U)
assert slope_over_U == 1/(m-t)
assert s.factor(curvature_over_U - (2*t+3)/((m-t)*(m-t-1))) == 0
print("consecutive secant slope / U_t =", slope_over_U)
print("increase in consecutive slope / U_t =", curvature_over_U)

# Check the separating secant through the two negative weights against
# the original, unpaired binomial sums, including the boundary m=h+b+4.
def check(b,h,m):
    ts = (h,h+3,h+b,h+b+3)
    xs = [z*(z+1) for z in ts]
    ds = [comb(2*m,m+z)-comb(2*m,m+z+1) for z in ts]
    us = [Fraction(2*z+1,d) for z,d in zip(ts,ds)]
    a = (us[2]-us[1])/(xs[2]-xs[1])
    c = us[1]-a*xs[1]
    residual = [u-(a*x+c) for x,u in zip(xs,us)]
    assert [s.sign(v) for v in residual] == [1,0,0,1]
    R = (0,1,3,4,b,b+1,b+3,b+4)
    def A(y):
        return sum((-1)**r*comb(2*y,y+h+r) for r in R)
    gap = sum(e*d*v for e,d,v in zip(sign,ds,residual))
    assert gap == a*2*m*(2*m-1)*A(m-1) - (a*m*(m+1)+c)*A(m)
    assert gap > 0
    return gap

print("exact secant gap at b=5,h=1,m=10:", check(5,1,10))
cases = [(B,H,M) for B in range(5,26,2) for H in (1,2,17,64)
         for M in (H+B+4,H+B+5,4097)]
for B,H,M in cases:
    check(B,H,M)
print("positive secant gap in all", len(cases), "exact checks")
```
