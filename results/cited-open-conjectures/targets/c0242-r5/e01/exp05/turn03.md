```python
from fractions import Fraction
from math import comb
import sympy as s

m, t, h, b = s.symbols("m t h b")
x = t*(t+1)
# U_t = (m-t)! (m+t+1)! / (2m)!, so this ratio is rational.
ratio = (m+t+2)/(m-t)
slope = s.cancel((ratio-1)/(x.subs(t,t+1)-x))
increase = s.cancel(ratio*slope.subs(t,t+1)-slope)
assert s.cancel(slope - 1/(m-t)) == 0
assert s.cancel(increase - (2*t+3)/((m-t)*(m-t-1))) == 0
print("secant slope / U_t:", s.factor(slope))
print("next slope minus this slope, divided by U_t:", s.factor(increase))

T = (h,h+3,h+b,h+b+3)
signs = (1,-1,-1,1)
assert s.expand(sum(e*(2*z+1) for e,z in zip(signs,T))) == 0
row_ratio = (m-t)*(m+t+1)/(2*m*(2*m-1))
assert s.cancel(row_ratio - (m*(m+1)-x)/(2*m*(2*m-1))) == 0

def check(b,h,m):
    ts = (h,h+3,h+b,h+b+3)
    rs = (0,1,3,4,b,b+1,b+3,b+4)
    def C(y,z):
        return comb(2*y,y+z)
    def A(y):
        return sum((-1)**r*C(y,h+r) for r in rs)
    xs = [z*(z+1) for z in ts]
    ds = [C(m,z)-C(m,z+1) for z in ts]
    us = [Fraction(2*z+1,d) for z,d in zip(ts,ds)]
    for z,d,xx in zip(ts,ds,xs):
        assert 2*m*(2*m-1)*(C(m-1,z)-C(m-1,z+1)) == (m*(m+1)-xx)*d

    # Extrapolate the secant through the middle two points.
    a = (us[2]-us[1])/(xs[2]-xs[1])
    c = us[1]-a*xs[1]
    residual = [u-a*xx-c for xx,u in zip(xs,us)]
    assert a > 0 and residual[0] > 0 and residual[1:3] == [0,0] and residual[3] > 0
    gap = sum(e*d*v for e,d,v in zip(signs,ds,residual))
    am, prev = A(m), A(m-1)
    assert gap == a*2*m*(2*m-1)*prev - (a*m*(m+1)+c)*am
    assert gap > 0

    # Independently connect A(m), A(m-1) to the paper's moments.
    supp = [m+side*(h+r) for r in rs for side in (-1,1)]
    moments = [sum((-1)**k*comb(2*m,k)*(k-m)**j for k in supp) for j in range(4)]
    scale = 2*(-1)**(m+h)
    assert moments == [scale*am, 0, scale*(m*m*am-2*m*(2*m-1)*prev), 0]
    return am, prev, a, c, gap, moments

print("b=5,h=1,m=10: A(m), A(m-1), slope, intercept, gap, centered moments:")
print(check(5,1,10))
cases = [(B,H,M) for B in range(5,26,2) for H in (1,2,17,64)
         for M in (H+B+4,H+B+5,4097)]
for B,H,M in cases:
    check(B,H,M)
print("Exact positive gaps and moment identities:", len(cases), "of", len(cases))
```
